import Tests.Fuzz.Common

/-!
# Fuzz target `filters`: the stream decoders (Plan.md §6 Phase 3, §7; task 13.7)

Every case picks one codec and calls its entry point(s) on one input:

| entry | call |
|---|---|
| `flate`, `flate-lenient` | `Core.Filter.decodeOne … .flate` (strict, lenient; predictor from the parameters) |
| `lzw` | `decodeOne … .lzw` (`/EarlyChange`, predictor) |
| `asciiHex`, `ascii85`, `runLength` | `decodeOne` |
| `predictor` | `Core.Filter.predict` (PNG 10–15 and TIFF 2 with random `/Colors`, `/BitsPerComponent`, `/Columns`) |
| `chain` | `Core.Filter.decodeStream` on a stream dictionary (`/Filter` arrays, `/DecodeParms`, `/DL`) |
| `ccitt` | `Quarantine.CCITT.decode` (random `/K`, `/Columns`, `/EndOfLine`, `/EncodedByteAlign`, …) |
| `dct` | `Quarantine.DCT.decode` (random reduced-size scale) |
| `jpx` | `Quarantine.JPX.decode` (width and height of the source stream, or random) |

Inputs: streams of the seed PDFs (`Tests/golden`, `Tests/adversarial`, `Tests/fixtures-type3`,
`Tests/images`; the JPEG files of `Tests/images` as DCT data), data encoded by the encoders of
the code base (`Deflate.zlibFixed`, `zlibStored`, `asciiHexEncode`, `ascii85Encode`,
`runLengthEncode`) and by a small LZW encoder here, stacked into chains; mutations of all of
these; random bytes. With `--long`, the same at `10^3 .. 9*10^6` bytes (encoded data, all-white
CCITT rows, repeated slices of seeds).

**Property** (a round trip): an encoded input that was not mutated must decode, strictly and
leniently, to exactly the data that was encoded (`decode (encode x) = x`).

Limits: `flim` lowers the per-stream output cap to 16 MiB and the image cap to 4 Mpixel (the
defaults are 256 MiB and 256 Mpixel), so the fixed part of the budget covers a decompression
bomb. The size a budget scales with is the input plus, for encoded data, the encoded data's
size (decoding is linear in input and output).
-/

namespace SafePdf.Fuzz.Filters

open SafePdf SafePdf.Fuzz SafePdf.Core

/-- Limits of the filter target (see the module doc). -/
def flim : Limits := { maxDecodedStreamBytes := 16 <<< 20, maxImagePixels := 1 <<< 22 }

/-! ## LZW encoder (ISO 32000-2 §7.4.4, `/EarlyChange 1`) -/

/-- MSB-first bit writer: output, pending bits, their count. -/
structure Bits where
  /-- Bytes written. -/
  out : ByteArray := .empty
  /-- Pending bits. -/
  acc : Nat := 0
  /-- Number of pending bits. -/
  n : Nat := 0

/-- Append the `w`-bit code `c`. -/
def Bits.put (b : Bits) (c w : Nat) : Bits := Id.run do
  let mut acc := (b.acc <<< w) ||| c
  let mut n := b.n + w
  let mut out := b.out
  while n ≥ 8 do
    out := out.push ((acc >>> (n - 8)) &&& 255).toUInt8
    n := n - 8
    acc := acc &&& ((1 <<< n) - 1)
  return { out, acc, n }

/-- Flush the pending bits (zero padded). -/
def Bits.finish (b : Bits) : ByteArray :=
  if b.n == 0 then b.out else b.out.push ((b.acc <<< (8 - b.n)) &&& 255).toUInt8

/-- LZW-encode `data` the way the decoder (`Core.Filter.LZW`) reads it: a clear code first,
the code width of the decoder's table (`LZW.codeWidth true`), a clear code when the table
nears 4096 entries, `EOD` last. -/
def lzwEncode (data : ByteArray) : ByteArray := Id.run do
  let mut bits : Bits := {}
  let mut dict : Std.HashMap (Nat × UInt8) Nat := {}
  let mut next := 258
  let mut k := 0  -- codes emitted since the last clear
  let width (k : Nat) : Nat := Filter.LZW.codeWidth true (258 + (k - 1))
  bits := bits.put 256 9
  let mut cur : Option Nat := none
  for b in data.toList do
    match cur with
    | none => cur := some b.toNat
    | some c =>
      match dict[(c, b)]? with
      | some code => cur := some code
      | none =>
        bits := bits.put c (width k)
        k := k + 1
        if next < 4000 then
          dict := dict.insert (c, b) next
          next := next + 1
        else
          bits := bits.put 256 (width k)
          dict := {}
          next := 258
          k := 0
        cur := some b.toNat
  if let some c := cur then
    bits := bits.put c (width k)
    k := k + 1
  bits := bits.put 257 (width k)
  return bits.finish

/-! ## Plain data -/

/-- Data to encode, `n` bytes: random, a repeated short pattern, text-like, or long runs. -/
def plainData (g : Rng) (n : Nat) : ByteArray × Rng :=
  let (k, g) := g.below 4
  match k with
  | 0 => g.bytes n
  | 1 =>
    let (l, g) := g.below 16
    let (u, g) := g.bytes (l + 1)
    ((repeatBytes u (n / (l + 1) + 1)).extract 0 n, g)
  | 2 =>
    let (u, g) := g.bytes 64
    (⟨((repeatBytes u (n / 64 + 1)).extract 0 n).data.map fun b => 32 + b % 95⟩, g)
  | _ => Id.run do
    let mut g := g
    let mut out := ByteArray.emptyWithCapacity n
    while out.size < n do
      let (v, g') := g.byte
      let (l, g') := g'.below 300
      g := g'
      out := out ++ repeatBytes ⟨#[v]⟩ (l + 1)
    return (out.extract 0 n, g)

/-! ## Cases -/

/-- Codecs, numbered as the case generator picks them. -/
def codecs : Array String :=
  #["flate", "lzw", "asciiHex", "ascii85", "runLength", "predictor", "chain", "ccitt", "dct", "jpx"]

/-- Filter names of the codecs 0–4 (and their abbreviations) for `/Filter`. -/
def filterNames : Array (Array String) :=
  #[#["FlateDecode", "Fl"], #["LZWDecode", "LZW"], #["ASCIIHexDecode", "AHx"],
    #["ASCII85Decode", "A85"], #["RunLengthDecode", "RL"]]

/-- Encode with byte codec `c` (0–4). -/
def encode (c : Nat) (b : ByteArray) (fixed : Bool) : ByteArray :=
  match c with
  | 0 => if fixed then Filter.Deflate.zlibFixed b else Filter.Deflate.zlibStored b
  | 1 => lzwEncode b
  | 2 => Filter.Ascii.asciiHexEncode b
  | 3 => Filter.Ascii.ascii85Encode b
  | _ => Filter.RunLength.runLengthEncode b

/-- A name object. -/
def nm (s : String) : PdfObject := .name (Name.ofString s)

/-- A dictionary from string keys. -/
def dict (kvs : List (String × PdfObject)) : Dict := kvs.map fun (k, v) => (Name.ofString k, v)

/-- Material of one case. -/
structure Input where
  /-- The codec. -/
  codec : Nat
  /-- The data. -/
  bytes : ByteArray
  /-- `/DecodeParms` (byte codecs, predictor) or the whole stream dictionary (chain). -/
  parms : Dict := []
  /-- The data that must come out (an unmutated encoding). -/
  expect : Option ByteArray := none
  /-- CCITT parameters and row count. -/
  ccitt : Quarantine.CCITT.Params := {}
  /-- CCITT row count, DCT scale. -/
  rows : Nat := 0
  /-- JPX width and height. -/
  wh : Nat × Nat := (0, 0)
  /-- Strict decoding (chain). -/
  strict : Bool := true
  /-- Description. -/
  desc : String

/-- Seed material: per codec, (data, parameters) of the seed streams. -/
structure Pool where
  /-- Per codec. -/
  items : Array (Array (ByteArray × Dict))

/-- The pool of the seed streams and files. -/
def poolOf (files : Array (System.FilePath × ByteArray)) : Pool := Id.run do
  let streams := harvestStreams files
  let mut items : Array (Array (ByteArray × Dict)) := codecs.map fun _ => #[]
  let parmsOf (s : SafePdf.Stream) : Dict :=
    match skey? s "DecodeParms" with
    | some (.dict d) => d
    | some (.array [.dict d]) => d
    | _ => []
  for s in streams do
    for c in [0:5] do
      if (filterNames[c]?.getD #[]).any (hasFilter s) then
        items := items.modify c (·.push (s.data, parmsOf s))
    if s.data.size ≤ (1 <<< 20) && (skey? s "Filter").isSome then
      items := items.modify 6 (·.push (s.data, s.dict))
    if hasFilter s "CCITTFaxDecode" || hasFilter s "CCF" then
      items := items.modify 7 (·.push (s.data, parmsOf s))
    if hasFilter s "DCTDecode" || hasFilter s "DCT" then
      items := items.modify 8 (·.push (s.data, []))
    if hasFilter s "JPXDecode" then
      items := items.modify 9 (·.push (s.data, s.dict))
  for (p, b) in files do
    if p.extension == some "jpg" then items := items.modify 8 (·.push (b, []))
  return ⟨items⟩

/-- Random predictor parameters. -/
def genPredParms (g : Rng) : Dict × Rng :=
  let (pr, g) := g.pick #[1, 2, 10, 11, 12, 13, 14, 15, 3] 12
  let (co, g) := g.pick #[1, 2, 3, 4, 33, 0] 1
  let (bpc, g) := g.pick #[1, 2, 4, 8, 16, 5] 8
  let (cols, g) := g.pick #[1, 2, 5, 17, 100, 1000, 0] 5
  (dict [("Predictor", .int pr), ("Colors", .int co), ("BitsPerComponent", .int bpc),
    ("Columns", .int cols)], g)

/-- Random CCITT parameters. -/
def genCcitt (g : Rng) : Quarantine.CCITT.Params × Rng :=
  let (k, g) := g.pick #[-1, 0, 1, 4] (-1 : Int)
  let (cols, g) := g.pick #[8, 16, 100, 1728, 2560, 1] 1728
  let (eol, g) := g.oneIn 4
  let (al, g) := g.oneIn 4
  let (eob, g) := g.oneIn 2
  let (b1, g) := g.oneIn 2
  ({ k, columns := cols, endOfLine := eol, byteAlign := al, endOfBlock := !eob, blackIs1 := b1 }, g)

/-- Mutate `b` (one to eight mutations, spliced with itself). -/
def mutBytes (g : Rng) (b : ByteArray) : ByteArray × Rng :=
  let (k, g) := g.below 8
  mutate g b b (k + 1)

/-- A seed of codec `c` (data, parameters), if the pool has one. -/
def seedOf (g : Rng) (pool : Pool) (c : Nat) : Option (ByteArray × Dict) × Rng :=
  let xs := pool.items[c]?.getD #[]
  let (i, g) := g.below xs.size
  (xs[i]?, g)

/-- Generate the input of one case: `size` is the size of plain data or of a repeated input. -/
def genInput (g : Rng) (pool : Pool) (c size : Nat) (long : Bool) : Input × Rng :=
  let (mode, g) := g.below 4
  match c with
  | 0 | 1 | 2 | 3 | 4 =>
    let (parms, g) := if c ≤ 1 then
        let (p, g) := g.oneIn 3
        if p then genPredParms g else ([], g)
      else ([], g)
    if mode ≤ 1 then
      let (plain, g) := plainData g size
      let (fixed, g) := g.oneIn 4
      let enc := encode c plain (!fixed)
      if mode == 0 then
        ({ codec := c, bytes := enc, expect := some plain,
           desc := s!"encoded {plain.size}" }, g)
      else
        let (m, g) := mutBytes g enc
        ({ codec := c, bytes := m, parms,
           desc := s!"encoded {plain.size} mutated" }, g)
    else if mode == 2 then
      match seedOf g pool c with
      | (some (b, p), g) =>
        if long then
          let (u, g) := g.below (b.size + 1)
          let (n, g) := repCount g 16 size
          let part := b.extract u (u + 16)
          ({ codec := c, bytes := b.extract 0 u ++ repeatBytes part n ++ b.extract u b.size,
             parms := p, desc := s!"seed slice x{n}" }, g)
        else
          let (m, g) := mutBytes g b
          ({ codec := c, bytes := m, parms := p, desc := "seed mutated" }, g)
      | (none, g) => let (b, g) := g.bytes size; ({ codec := c, bytes := b, parms, desc := "random" }, g)
    else
      let (b, g) := g.bytes size
      ({ codec := c, bytes := b, parms, desc := "random" }, g)
  | 5 =>
    let (parms, g) := genPredParms g
    let (b, g) := g.bytes size
    -- rows with plausible PNG filter-type bytes
    let b := if mode ≤ 1 then ⟨b.data.mapIdx fun i x => if i % 7 == 0 then x % 6 else x⟩ else b
    ({ codec := c, bytes := b, parms, desc := "predictor rows" }, g)
  | 6 =>
    if mode ≤ 1 then
      -- a chain of one to three byte codecs over plain data, outermost filter first
      let (n, g) := g.below 3
      let (cs, g) := (List.range (n + 1)).foldl (init := ([], g)) fun (acc, g) _ =>
        let (x, g) := g.below 5; (x :: acc, g)
      let (plain, g) := plainData g size
      let enc := cs.reverse.foldl (fun b x => encode x b true) plain
      let names := cs.map fun x => nm ((filterNames[x]?.getD #["?"])[0]?.getD "?")
      let d := dict [("Filter", .array names), ("Length", .int enc.size),
        ("DL", .int plain.size)]
      if mode == 0 then
        ({ codec := c, bytes := enc, parms := d, expect := some plain,
           desc := s!"chain {cs} {plain.size}" }, g)
      else
        let (m, g) := mutBytes g enc
        let (st, g) := g.oneIn 2
        ({ codec := c, bytes := m, parms := d, strict := !st,
           desc := s!"chain {cs} {plain.size} mutated" }, g)
    else
      match seedOf g pool c with
      | (some (b, d), g) =>
        let (m, g) := mutBytes g b
        let (st, g) := g.oneIn 2
        ({ codec := c, bytes := m, parms := d, strict := !st, desc := "seed stream mutated" }, g)
      | (none, g) => ({ codec := c, bytes := .empty, desc := "empty" }, g)
  | 7 =>
    let (p, g) := genCcitt g
    let stride := (p.columns + 7) / 8
    let (rows, g) := if long then (flim.maxDecodedStreamBytes / max 1 stride, g)
      else let (r, g) := g.below 4096; (r + 1, g)
    if mode == 0 && long then
      -- all-white rows: one `V0` bit per row in two-dimensional coding
      ({ codec := c, bytes := repeatBytes ⟨#[255]⟩ size,
         ccitt := { p with k := -1, endOfLine := false, byteAlign := false }, rows,
         desc := s!"white rows {size}" }, g)
    else
      match seedOf g pool c with
      | (some (b, _), g) =>
        if mode ≤ 1 then
          let (m, g) := mutBytes g b
          ({ codec := c, bytes := m, ccitt := p, rows, desc := "seed mutated" }, g)
        else
          let (n, g) := g.below 64
          let u := b.extract n (n + 8)
          let (k, g) := repCount g 8 size
          ({ codec := c, bytes := b.extract 0 n ++ repeatBytes u k, ccitt := p, rows,
             desc := s!"seed slice x{k}" }, g)
      | (none, g) =>
        let (b, g) := g.bytes size
        ({ codec := c, bytes := b, ccitt := p, rows, desc := "random" }, g)
  | 8 =>
    let (sc, g) := g.below 4
    match seedOf g pool c with
    | (some (b, _), g) =>
      if long then
        let (u, g) := g.below (b.size + 1)
        let (l, g) := g.below 64
        let part := b.extract u (u + l + 1)
        let (n, g) := repCount g (l + 1) size
        ({ codec := c, bytes := b.extract 0 u ++ repeatBytes part n ++ b.extract u b.size,
           rows := sc, desc := s!"seed slice x{n}" }, g)
      else
        let (m, g) := mutBytes g b
        ({ codec := c, bytes := m, rows := sc, desc := "seed mutated" }, g)
    | (none, g) =>
      let (b, g) := g.bytes size
      ({ codec := c, bytes := b, rows := sc, desc := "random" }, g)
  | _ =>
    let (w, g) := g.below 2048
    let (h, g) := g.below 2048
    match seedOf g pool c with
    | (some (b, d), g) =>
      let wh := match d.get? (Name.ofString "Width"), d.get? (Name.ofString "Height") with
        | some (.int w), some (.int h) => (w.toNat, h.toNat)
        | _, _ => (w + 1, h + 1)
      let (m, g) := mutBytes g b
      ({ codec := c, bytes := m, wh, desc := "seed mutated" }, g)
    | (none, g) =>
      let (b, g) := g.bytes size
      ({ codec := c, bytes := b, wh := (w + 1, h + 1), desc := "random" }, g)

/-- Entry points: per codec. -/
def entries : Array String :=
  #["flate", "flate-lenient", "lzw", "asciiHex", "ascii85", "runLength", "predictor", "chain",
    "ccitt", "dct", "jpx"]

/-- The entry points of codec `c`. -/
def entriesOf (c : Nat) : List Nat :=
  match c with
  | 0 => [0, 1]
  | 1 => [2]
  | 2 => [3]
  | 3 => [4]
  | 4 => [5]
  | 5 => [6]
  | 6 => [7]
  | 7 => [8]
  | 8 => [9]
  | _ => [10]

/-- An outcome with the round-trip property against `expect`. -/
def check (expect : Option ByteArray) (r : Except Error ByteArray) : Outcome :=
  match expect, r with
  | none, r => Outcome.of r
  | some x, .ok y =>
    if x.data == y.data then ⟨0, none, none⟩
    else ⟨0, some s!"round trip: {x.size} bytes encoded, {y.size} decoded, differing", none⟩
  | some x, .error e =>
    ⟨classify r, some s!"round trip: {x.size} bytes encoded do not decode: {repr e}", none⟩

/-- Run entry point `k` on an input. -/
def runEntry (inp : Input) (k : Nat) : Option Outcome :=
  if !(entriesOf inp.codec).contains k then none else
  let b := inp.bytes
  some <| match k with
  | 0 => check inp.expect (Filter.decodeOne flim true .flate inp.parms b)
  | 1 => check inp.expect (Filter.decodeOne flim false .flate inp.parms b)
  | 2 => check inp.expect (Filter.decodeOne flim true .lzw inp.parms b)
  | 3 => check inp.expect (Filter.decodeOne flim true .asciiHex inp.parms b)
  | 4 => check inp.expect (Filter.decodeOne flim true .ascii85 inp.parms b)
  | 5 => check inp.expect (Filter.decodeOne flim true .runLength inp.parms b)
  | 6 => Outcome.of (Filter.predict inp.parms b)
  | 7 => check inp.expect (match Filter.decodeStream flim inp.parms b inp.strict with
      | .ok d => .ok d.bytes
      | .error e => .error e)
  | 8 => Outcome.of (Quarantine.CCITT.decode flim inp.ccitt inp.rows b)
  | 9 => Outcome.of (Quarantine.DCT.decode flim none b inp.rows)
  | _ => Outcome.of (Quarantine.JPX.decode flim inp.wh.1 inp.wh.2 b)

/-- One case. -/
def genCase (cfg : Config) (pool : Pool) (g : Rng) : Case × Rng :=
  let (c, g) := g.below codecs.size
  let (size, g) := if cfg.long then
      let (n, g) := repCount g 1 cfg.longBytes
      (n, g)
    else g.below (cfg.maxLen + 1)
  let (inp, g) := genInput g pool c size cfg.long
  let work := inp.bytes.size + (inp.expect.map (·.size)).getD 0
  ({ input := inp.bytes, work, desc := s!"{codecs[c]?.getD "?"} {inp.desc}",
     run := runEntry inp }, g)

/-- Budgets (microseconds per KiB of input plus encoded data); see `docs/oss-fuzz.md`. -/
def budgetUs : Array Nat := #[3000, 3000, 3000, 3000, 3000, 3000, 3000, 6000, 6000, 6000, 6000]

/-- The `filters` target. -/
def target : Target where
  name := "filters"
  entries := entries
  budgetUs := budgetUs
  baseMs := 4000
  recipeNames := #[]
  seedDirs := ["Tests/golden", "Tests/adversarial", "Tests/fixtures-type3", "Tests/images"]
  load cfg files := do
    let pool := poolOf files
    IO.println s!"fuzz: [filters] seed streams per codec: \
      {(codecs.zip (pool.items.map (·.size))).toList}"
    return genCase cfg pool

end SafePdf.Fuzz.Filters
