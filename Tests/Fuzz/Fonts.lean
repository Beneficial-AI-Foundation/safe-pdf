import Tests.Fuzz.Common

/-!
# Fuzz target `fonts`: the font parsers (Plan.md §6 Phase 6, §7; task 13.7)

Every case picks one font format and calls its entry point:

| entry | call |
|---|---|
| `truetype` | `Core.Font.TrueType.parse` (each face of a collection: `parseFace`), then `glyphOutline` of every glyph |
| `cff` | `Core.Font.CFF.parse` (charstrings run under `fontFuel`), then `outline` of every glyph |
| `type1` | `Core.Font.Type1.parse` (cleartext, eexec, charstrings), then `outline` of every glyph |
| `cmap` | `Core.Font.CMap.parse`, then `CMap.decode` of the whole input |

Seeds: the font files of `Tests/fonts` and `Tests/fixtures-subst`, and the decoded streams of the
seed PDFs (`Tests/golden`, `Tests/adversarial`), sorted by sniffing (`sfnt`/`true`/`OTTO`/`ttcf`
→ TrueType; CFF header → CFF; `%!PS-AdobeFont`, `%!FontType1`, PFB → Type 1; `begincmap`,
`beginbfchar`, … → CMap), plus built-in CMaps. Short inputs are mutations of these or random
bytes. With `--long`, built fonts of `10^3 ..` bytes up to `--long-bytes`: a TrueType font of
many glyphs with many points and chains of composite glyphs (`ttFont`), a CFF font of many
charstrings calling local subroutines (`cffFont`), a Type 1 font with an eexec section of many
charstrings and subroutines (`t1Font`), CMap repetition recipes, and repeated slices of seeds.

The calls are total; no property beyond the linear budget. The size a budget scales with is
the input's. CMap inputs are as large as any other kind (`--long-bytes`) and the whole input is
decoded with the CMap parsed from it: findings F2 and F3 (`Tests/Fuzz/findings/README.md`:
`CMap.parse` quadratic in the entries, `CMap.lookup` scanning every range per code) are fixed
(task 13.39), and the former caps (32 KiB of CMap, 512 decoded bytes) are gone. One shape stays
filtered: finding F6, unterminated literal strings, which make `CMap.tokenize` quadratic
(`runCMap`, counted as known; `--findings` lifts it).
-/

namespace SafePdf.Fuzz.Fonts

open SafePdf SafePdf.Fuzz SafePdf.Core

/-- Limits of the font target (the defaults). -/
def lim : Limits := Limits.default

/-! ## Byte helpers -/

/-- Big-endian 16-bit. -/
def u16 (n : Nat) : ByteArray := ⟨#[(n >>> 8 % 256).toUInt8, (n % 256).toUInt8]⟩

/-- Big-endian 32-bit. -/
def u32 (n : Nat) : ByteArray :=
  ⟨#[(n >>> 24 % 256).toUInt8, (n >>> 16 % 256).toUInt8, (n >>> 8 % 256).toUInt8, (n % 256).toUInt8]⟩

/-- Big-endian signed 16-bit. -/
def i16 (i : Int) : ByteArray := u16 (if i < 0 then (65536 + i).toNat else i.toNat)

/-- Concatenate. -/
def cat (xs : List ByteArray) : ByteArray := xs.foldl (· ++ ·) .empty

/-! ## TrueType builder -/

/-- A simple glyph: one closed contour of `p ≥ 3` on-curve points (a zigzag square). -/
def ttSimple (p : Nat) : ByteArray :=
  let p := max 3 p
  let xs := (List.range p).map fun i => if i % 2 == 0 then (10 : Int) else -9
  let ys := (List.range p).map fun i => if i % 4 < 2 then (7 : Int) else -6
  cat ([i16 1, i16 0, i16 (-100), i16 100, i16 100, u16 (p - 1), u16 0] ++
    [⟨Array.replicate p 1⟩] ++ xs.map i16 ++ ys.map i16)

/-- A composite glyph with one component: glyph `child`, offset `(5, 5)`. -/
def ttComposite (child : Nat) : ByteArray :=
  cat [i16 (-1), i16 0, i16 0, i16 100, i16 100, u16 0x0003, u16 child, i16 5, i16 5]

/-- Pad to a multiple of 4. -/
def pad4 (b : ByteArray) : ByteArray := b ++ ⟨Array.replicate ((4 - b.size % 4) % 4) 0⟩

/-- An `sfnt` from tagged tables (sorted by tag; checksums zero). -/
def sfnt (tables : List (String × ByteArray)) : ByteArray :=
  let n := tables.length
  let hdr := cat [u32 0x00010000, u16 n, u16 16, u16 0, u16 (n * 16 - 16)]
  let start := 12 + 16 * n
  let (recs, body, _) := tables.foldl (init := (ByteArray.empty, ByteArray.empty, start))
    fun (recs, body, off) (tag, t) =>
      let t' := pad4 t
      (recs ++ tag.toUTF8 ++ u32 0 ++ u32 off ++ u32 t.size, body ++ t', off + t'.size)
  hdr ++ recs ++ body

/-- A TrueType font of `n` glyphs: glyph `i` is simple with `p` points, or (every `comp`-th,
`comp > 0`) a composite of glyph `i - 1`, so composites form chains. -/
def ttFont (n p comp : Nat) : ByteArray := Id.run do
  let mut glyf := ByteArray.empty
  let mut loca := u32 0
  for i in [0:n] do
    let gl := if comp > 0 && i > 0 && i % comp == 0 then ttComposite (i - 1) else ttSimple p
    glyf := glyf ++ pad4 gl
    loca := loca ++ u32 glyf.size
  let head := cat [u32 0x00010000, u32 0x00010000, u32 0, u32 0x5F0F3CF5, u16 0, u16 1000,
    ⟨Array.replicate 16 0⟩, i16 (-100), i16 (-100), i16 1000, i16 1000, u16 0, u16 8, i16 2,
    i16 1, i16 0]
  let hhea := cat [u32 0x00010000, i16 800, i16 (-200), i16 0, u16 1000, i16 0, i16 0,
    i16 1000, i16 1, i16 0, i16 0, ⟨Array.replicate 8 0⟩, i16 0, u16 n]
  let maxp := cat [u32 0x00005000, u16 n]
  let hmtx := cat ((List.range n).map fun _ => cat [u16 500, i16 0])
  let last := min (32 + n - 1) 0xFFFE
  let cmap4 := cat [u16 4, u16 32, u16 0, u16 4, u16 4, u16 1, u16 0, u16 last, u16 0xFFFF,
    u16 0, u16 32, u16 0xFFFF, u16 (65536 + 1 - 32), u16 1, u16 0, u16 0]
  let cmap := cat [u16 0, u16 1, u16 3, u16 1, u32 12] ++ cmap4
  return sfnt [("cmap", cmap), ("glyf", glyf), ("head", head), ("hhea", hhea),
    ("hmtx", hmtx), ("loca", loca), ("maxp", maxp)]

/-! ## CFF builder -/

/-- Type 2 charstring number (−1131 … 1131). -/
def t2num (v : Int) : ByteArray :=
  if -107 ≤ v && v ≤ 107 then ⟨#[(v + 139).toNat.toUInt8]⟩
  else if 108 ≤ v then let w := (v - 108).toNat; ⟨#[(w / 256 + 247).toUInt8, (w % 256).toUInt8]⟩
  else let w := (-v - 108).toNat; ⟨#[(w / 256 + 251).toUInt8, (w % 256).toUInt8]⟩

/-- A CFF INDEX with 4-byte offsets (count 0: two bytes). -/
def cffIndex (items : List ByteArray) : ByteArray :=
  if items.isEmpty then u16 0 else
  let offs := items.foldl (init := ([1], 1)) fun (acc, o) it => ((o + it.size) :: acc, o + it.size)
  cat ([u16 items.length, ⟨#[4]⟩] ++ offs.1.reverse.map u32 ++ items)

/-- A DICT integer operand (5-byte form). -/
def dictInt (v : Nat) : ByteArray := ⟨#[29]⟩ ++ u32 v

/-- Subroutine bias (Type 2 §4.7). -/
def bias (n : Nat) : Int := if n < 1240 then 107 else if n < 33900 then 1131 else 32768

/-- A CFF font of `n` charstrings with `p` line segments each, calling one of `s` local
subroutines when `s > 0`. -/
def cffFont (n p s : Nat) : ByteArray :=
  let seg (i : Nat) : ByteArray := if i % 2 == 0 then t2num 10 ++ t2num 0 ++ ⟨#[5]⟩
    else t2num 0 ++ t2num 10 ++ ⟨#[5]⟩
  let glyph (i : Nat) : ByteArray :=
    t2num 0 ++ t2num 0 ++ ⟨#[21]⟩ ++ cat ((List.range p).map seg) ++
      (if s > 0 then t2num ((i % s : Nat) - bias s) ++ ⟨#[10]⟩ else .empty) ++ ⟨#[14]⟩
  let subr := t2num 5 ++ t2num 5 ++ ⟨#[5, 11]⟩
  let header : ByteArray := ⟨#[1, 0, 4, 4]⟩
  let nameIdx := cffIndex ["Fuzz".toUTF8]
  let strIdx := cffIndex []
  let gsubrIdx := cffIndex []
  let csIdx := cffIndex ((List.range n).map glyph)
  let topSize := 2 + 1 + 2 * 4 + 17
  let csOff := header.size + nameIdx.size + topSize + strIdx.size + gsubrIdx.size
  let privOff := csOff + csIdx.size
  let priv := if s > 0 then dictInt 6 ++ ⟨#[19]⟩ else ⟨#[139, 139, 139, 139, 139, 20]⟩
  let top := dictInt csOff ++ ⟨#[17]⟩ ++ dictInt priv.size ++ dictInt privOff ++ ⟨#[18]⟩
  let subrs := if s > 0 then cffIndex ((List.range s).map fun _ => subr) else .empty
  cat [header, nameIdx, cffIndex [top], strIdx, gsubrIdx, csIdx, priv, subrs]

/-! ## Type 1 builder -/

/-- Type 1 encryption of `lead ++ plain` with key `r`. -/
def t1Encrypt (plain : ByteArray) (r : Nat) (lead : ByteArray) : ByteArray := Id.run do
  let mut r := r
  let mut out := ByteArray.emptyWithCapacity (lead.size + plain.size)
  for p in (lead ++ plain).toList do
    let c := p.toNat ^^^ (r >>> 8)
    r := ((c + r) * 52845 + 22719) % 65536
    out := out.push c.toUInt8
  return out

/-- Type 1 charstring number. -/
def t1num (v : Int) : ByteArray :=
  if -1131 ≤ v && v ≤ 1131 then t2num v else ⟨#[255]⟩ ++ u32 (if v < 0 then (4294967296 + v).toNat else v.toNat)

/-- An encrypted charstring (`lenIV 4`). -/
def t1cs (code : ByteArray) : ByteArray := t1Encrypt code 4330 ⟨#[0, 0, 0, 0]⟩

/-- A Type 1 font (as in a `/FontFile` stream) of `n` charstrings with `p` segments each,
calling one of `s` subroutines when `s > 0`. -/
def t1Font (n p s : Nat) : ByteArray :=
  let clear := "%!PS-AdobeFont-1.0: Fuzz 001\n11 dict begin\n/FontName /Fuzz def\n/PaintType 0 def\n\
    /FontType 1 def\n/FontMatrix [0.001 0 0 0.001 0 0] readonly def\n/Encoding 256 array\n\
    0 1 255 {1 index exch /.notdef put} for\n" ++
    String.join ((List.range (min n 256)).map fun i => s!"dup {i} /g{i} put\n") ++
    "readonly def\n/FontBBox {0 0 1000 1000} readonly def\ncurrentdict end\ncurrentfile eexec\n"
  let seg (i : Nat) : ByteArray := if i % 2 == 0 then t1num 10 ++ t1num 0 ++ ⟨#[5]⟩
    else t1num 0 ++ t1num 10 ++ ⟨#[5]⟩
  let glyph (i : Nat) : ByteArray :=
    t1num 0 ++ t1num 500 ++ ⟨#[13]⟩ ++ t1num 0 ++ t1num 0 ++ ⟨#[21]⟩ ++
      cat ((List.range p).map seg) ++
      (if s > 0 then t1num (4 + i % s) ++ ⟨#[10]⟩ else .empty) ++ ⟨#[9, 14]⟩
  let subrs : List ByteArray := ["3 0 callothersubr pop pop setcurrentpoint return",
    "0 1 callothersubr return", "0 2 callothersubr return", "return"].map fun _ => ⟨#[11]⟩
  let subrs := subrs ++ (List.range s).map fun _ => t1num 5 ++ t1num 5 ++ ⟨#[5, 11]⟩
  let priv := "dup /Private 8 dict dup begin\n/RD{string currentfile exch readstring pop}executeonly def\n\
    /ND{noaccess def}executeonly def\n/NP{noaccess put}executeonly def\n/lenIV 4 def\n".toUTF8 ++
    s!"/Subrs {subrs.length} array\n".toUTF8 ++
    cat ((List.zip (List.range subrs.length) subrs).map fun (i, c) =>
      let e := t1cs c; s!"dup {i} {e.size} RD ".toUTF8 ++ e ++ " NP\n".toUTF8) ++
    s!"ND\n2 index /CharStrings {n + 1} dict dup begin\n".toUTF8 ++
    (let e := t1cs (t1num 0 ++ t1num 500 ++ ⟨#[13, 14]⟩); s!"/.notdef {e.size} RD ".toUTF8 ++ e ++ " ND\n".toUTF8) ++
    cat ((List.range n).map fun i =>
      let e := t1cs (glyph i); s!"/g{i} {e.size} RD ".toUTF8 ++ e ++ " ND\n".toUTF8) ++
    "end\nend\nreadonly put\nnoaccess put\ndup /FontName get exch definefont pop\nmark currentfile closefile\n".toUTF8
  let trailer := String.join (List.replicate 8 (String.ofList (List.replicate 64 '0') ++ "\n")) ++ "cleartomark\n"
  clear.toUTF8 ++ t1Encrypt priv 55665 ⟨#[0x5a, 0x31, 0xc4, 0x08]⟩ ++ trailer.toUTF8

/-! ## CMaps -/

/-- CMap preamble. -/
def cmapPre : String :=
  "/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n/CMapName /Fuzz def\n\
  /CMapType 2 def\n1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n"

/-- CMap postamble. -/
def cmapPost : String := "endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n"

/-- Built-in CMaps. -/
def builtinCMaps : Array ByteArray :=
  #[(cmapPre ++ "2 beginbfchar\n<0003> <0020>\n<0024> <0041>\nendbfchar\n\
      1 beginbfrange\n<0030> <0039> <0030>\nendbfrange\n1 beginbfrange\n<0040> <0042> [<0061> <D835DC00> <00660069>]\nendbfrange\n" ++ cmapPost).toUTF8,
    (cmapPre ++ "1 begincidrange\n<0000> <00ff> 1\nendcidrange\n1 begincidchar\n<0100> 300\nendcidchar\n\
      1 beginnotdefrange\n<0000> <001f> 0\nendnotdefrange\n" ++ cmapPost).toUTF8,
    "/CIDInit /ProcSet findresource begin 12 dict begin begincmap /Fuzz usecmap \
      2 begincodespacerange <00> <80> <8140> <9FFC> endcodespacerange endcmap end end".toUTF8]

/-- CMap repetition recipes. -/
def recipes : Array Recipe :=
  #[{ name := "bfchar", pre := cmapPre ++ "100 beginbfchar\n", a := "<", b := "> <0041>\n",
      post := "endbfchar\n" ++ cmapPost, numbered := true },
    { name := "bfrange", pre := cmapPre ++ "100 beginbfrange\n", a := "<0000> <FFFF> <0041>\n",
      post := "endbfrange\n" ++ cmapPost },
    { name := "bfrange-array", pre := cmapPre ++ "100 beginbfrange\n",
      a := "<0000> <0002> [<0041> <0042> <0043>]\n", post := "endbfrange\n" ++ cmapPost },
    { name := "cidrange", pre := cmapPre ++ "100 begincidrange\n", a := "<0000> <FFFF> 1\n",
      post := "endcidrange\n" ++ cmapPost },
    { name := "codespace", pre := "begincmap 100 begincodespacerange\n", a := "<00> <FF> ",
      post := "endcodespacerange endcmap" },
    { name := "array-open", pre := cmapPre ++ "1 beginbfrange\n<0000> <0001> ", a := "[ ",
      post := "" },
    { name := "sections", pre := cmapPre, a := "1 beginbfchar <01> <41> endbfchar\n",
      post := cmapPost },
    { name := "hex-long", pre := cmapPre ++ "1 beginbfchar\n<01> <", a := "0041", post := ">\nendbfchar\n" ++ cmapPost }]

/-! ## Seeds -/

/-- Font kinds. -/
def kinds : Array String := #["truetype", "cff", "type1", "cmap"]

/-- Whether `pat` occurs in the first 64 KiB of `b`. -/
def contains (b : ByteArray) (pat : String) : Bool :=
  let hay := (b.extract 0 65536).toList
  let p := pat.toUTF8.toList
  let rec go : List UInt8 → Nat → Bool
    | [], _ => false
    | l@(_ :: rest), fuel + 0 =>
      if l.take p.length == p then true else match fuel with
        | 0 => false
        | f + 1 => go rest f
  go hay hay.length

/-- The kind of a font program by sniffing, if any. -/
def sniff (b : ByteArray) : Option Nat :=
  let w := b.extract 0 4
  if w.data == #[0, 1, 0, 0] || w.data == "true".toUTF8.data || w.data == "OTTO".toUTF8.data ||
    w.data == "ttcf".toUTF8.data then some 0
  else if (b[0]?) == some 1 && (b[1]?) == some 0 && b.size > 4 then some 1
  else if contains (b.extract 0 64) "%!PS-AdobeFont" || contains (b.extract 0 64) "%!FontType1" ||
    (b[0]?) == some 0x80 then some 2
  else if contains b "begincmap" || contains b "beginbfchar" || contains b "beginbfrange" ||
    contains b "begincidrange" || contains b "begincodespacerange" then some 3
  else none

/-- Seeds per kind: font files and decoded streams of the seed PDFs. -/
def poolOf (files : Array (System.FilePath × ByteArray)) : Array (Array ByteArray) := Id.run do
  let mut pool : Array (Array ByteArray) := kinds.map fun _ => #[]
  pool := pool.modify 3 (· ++ builtinCMaps)
  for (_, b) in files do
    if looksPdf b then continue
    if let some k := sniff b then pool := pool.modify k (·.push b)
  for s in harvestStreams files do
    match Filter.decodeStream lim s.dict s.data with
    | .ok (.data b) => if let some k := sniff b then pool := pool.modify k (·.push b)
    | _ => pure ()
  return pool

/-! ## Entry points -/

/-- Parse a TrueType font (each face of a collection) and outline every glyph. -/
def runTrueType (b : ByteArray) : Outcome :=
  let one (r : Except Error Font.TrueType.TTFont) : Nat :=
    match r with
    | .ok f => (List.range f.numGlyphs).foldl (fun n gid =>
        n + (if (f.glyphOutline gid).isSome then 1 else 0)) 0
    | .error _ => 0
  if Font.TrueType.isCollection b then
    let faces := (Font.TrueType.faceOffsets b).length
    let rs := (List.range faces).map fun i => Font.TrueType.parseFace lim b i
    let n := rs.foldl (fun n r => n + one r) 0
    ⟨if n > 0 || rs.any (fun r => match r with | .ok _ => true | _ => false) then 0 else
      match rs.head? with | some r => classify r | none => 1, none, none⟩
  else
    let r := Font.TrueType.parse lim b
    let _ := one r
    ⟨classify r, none, none⟩

/-- Parse a CFF font and outline every glyph. -/
def runCFF (b : ByteArray) : Outcome :=
  let r := Font.CFF.parse lim b
  match r with
  | .ok f =>
    let n := (List.range f.numGlyphs).foldl (fun n gid => n + (if (f.outline gid).isSome then 1 else 0)) 0
    ⟨if n ≥ 0 then 0 else 1, none, none⟩
  | .error _ => Outcome.of r

/-- Parse a Type 1 font and outline every glyph. -/
def runType1 (b : ByteArray) : Outcome :=
  let r := Font.Type1.parse lim b
  match r with
  | .ok f =>
    let n := f.glyphs.foldl (fun n g => n + (if (f.outline g.name).isSome then 1 else 0)) 0
    ⟨if n ≥ 0 then 0 else 1, none, none⟩
  | .error _ => Outcome.of r

/-- Parse a CMap and decode the whole input with it (a shown string as long as the CMap
stream: parsing is linear in the entries and each code is looked up in `O(log n)`, task
13.39). -/
def runCMapAll (b : ByteArray) : Outcome :=
  let m := Font.CMap.parse b
  let d := m.decode b.toList
  ⟨if d.isEmpty then 1 else 0, none, none⟩

/-- The number of `(` without a later `)` (escapes ignored): the shape of finding F6. -/
def unmatchedOpen (b : ByteArray) : Nat :=
  b.foldl (fun d x => if x == 40 then d + 1 else if x == 41 && d > 0 then d - 1 else d) 0

/-- Finding F6 (`Tests/Fuzz/findings/README.md`, found once task 13.39 lifted the CMap caps):
`CMap.tokenize` is quadratic in the number of unterminated literal strings (`Lex.next` scans each
one to the end of the input and reports the error at its start; lexing resumes one byte later).
The gating run cuts a CMap input of more than 32 KiB with more than `f6Unmatched` unmatched `(`
to its first 32 KiB and counts the case as known; `--findings` lifts the filter. -/
def f6Unmatched : Nat := 64

/-- The length an F6-shaped CMap input is cut to in the gating run. -/
def f6Bytes : Nat := 32768

/-- Parse a CMap and decode the whole input with it, under the F6 filter unless `findings`. -/
def runCMap (b : ByteArray) (findings : Bool) : Outcome :=
  if !findings && b.size > f6Bytes && unmatchedOpen b > f6Unmatched then
    { runCMapAll (b.extract 0 f6Bytes) with
      known := some "F6: unterminated literal strings, input cut to 32 KiB" }
  else runCMapAll b

/-- The case of font kind `k` on `input`. -/
def caseOf (cfg : Config) (k : Nat) (input : ByteArray) (desc : String) : Case :=
  let run (e : Nat) : Option Outcome :=
    if e != k then none else
    some <| match k with
    | 0 => runTrueType input
    | 1 => runCFF input
    | 2 => runType1 input
    | _ => runCMap input cfg.findings
  { input, work := input.size, desc := s!"{kinds[k]?.getD "?"} {desc}", run }

/-- One case: a kind and an input. -/
def genCase (cfg : Config) (pool : Array (Array ByteArray)) (g : Rng) : Case × Rng :=
  let (k, g) := g.below kinds.size
  -- the recipes are CMap shapes: `--recipe` selects the CMap kind
  let k := if cfg.recipe.isSome then 3 else k
  let kp := pool[k]?.getD #[]
  let (mode, g) := g.below 3
  let (input, desc, g) : ByteArray × String × Rng :=
    if cfg.long && (mode < 2 || cfg.recipe.isSome) then
      let (n, g) := repCount g 1 cfg.longBytes
      match k with
      | 0 =>
        let (glyphs, g) := g.pick #[16, 256, 1024, 4096, 5000, 65535] 256
        let (comp, g) := g.pick #[0, 2, 1, 7] 0
        let pts := max 3 (n / (glyphs * 4 + 1))
        (ttFont glyphs pts comp, s!"ttFont glyphs {glyphs} points {pts} comp {comp}", g)
      | 1 =>
        let (glyphs, g) := g.pick #[16, 256, 4096, 65535] 256
        let (subrs, g) := g.pick #[0, 1, 100, 2000] 0
        let pts := max 1 (n / (glyphs * 3 + 1))
        (cffFont glyphs pts subrs, s!"cffFont glyphs {glyphs} segs {pts} subrs {subrs}", g)
      | 2 =>
        let (glyphs, g) := g.pick #[16, 256, 4096, 10000] 256
        let (subrs, g) := g.pick #[0, 1, 100, 2000] 0
        let pts := max 1 (n / (glyphs * 3 + 1))
        (t1Font glyphs pts subrs, s!"t1Font glyphs {glyphs} segs {pts} subrs {subrs}", g)
      | _ =>
        genLongWith recipes g cfg.longBytes kp (recipeIndex recipes cfg.recipe) (pdfHeader := false)
    else if cfg.long then
      genLongWith #[] g cfg.longBytes kp none (pdfHeader := false)
    else genShortBytes g cfg.maxLen kp
  (caseOf cfg k input desc, g)

/-- Budgets (microseconds per KiB of input); see `docs/oss-fuzz.md`. -/
def budgetUs : Array Nat := #[1000, 2000, 2000, 3000]

/-- The `fonts` target. -/
def target : Target where
  name := "fonts"
  entries := kinds
  budgetUs := budgetUs
  recipeNames := recipes.map (·.name)
  seedDirs := ["Tests/fonts", "Tests/fixtures-subst", "Tests/golden", "Tests/adversarial"]
  load cfg files := do
    let pool := poolOf files
    IO.println s!"fuzz: [fonts] seeds per kind: {(kinds.zip (pool.map (·.size))).toList}"
    return genCase cfg pool
  replay cfg b := (sniff b).map fun k => caseOf cfg k b "replay"

end SafePdf.Fuzz.Fonts
