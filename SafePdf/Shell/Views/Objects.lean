import SafePdf.Shell.Views.Common

/-!
# `objects` view (Plan.md §6 MVP / visibility track, row M1; task 1.12)

Pretty-printed object tree of every indirect object in a file, diffable against
`qpdf --json`.

**Object discovery.** Phase 1 has no cross-reference table yet (Phase 2), so this unverified
shell code finds objects by a linear token scan: it lexes from offset 0 with
`Core.Lex.next`, and wherever the token stream reads `int n`, `int g`, keyword `obj` it calls
`SafePdf.parseIndirectAt` at the start of the `n` token. On success it resumes after
`endobj` (so stream data is skipped); on failure it records the error and resumes after the
`obj` keyword, except that a failed stream object (`<< … >> stream`) resumes after the next
`endstream` (or at end of input if there is none), so binary stream data is never lexed
(task 1.14: lexing binary data with unbalanced `(` is quadratic, since each unterminated
literal string runs to the end of the input and the scan then skips one byte). A lexer error
skips one byte; after the first unterminated literal string the scan lexes with
`Core.Lex.nextT` and one literal-end table per file, so an unterminated `(` costs `O(1)` after the
first (task 13.47). Task 13.52: after the first unterminated string or failed object, objects are
parsed with the same table too (`parseAt` = `Core.ObjParse.parseIndirectT`, `resumeAfterError`),
so `1 0 obj (` repeated no longer scans to the end of the input once per header, and a
`badNumber` error jumps over the rest of its malformed run (`Core.Lex.badEnd`). The scan before
13.47/13.52 is kept as `scanRef`; `scan_eq` proves the two equal (same headers, objects, errors,
in order). Every step advances at least one byte, and the loop carries fuel `bytes.size + 1`.

**Indirect `/Length`.** A second pass re-parses the objects that failed with `unsupported:
indirect /Length` through `Core.Xref.Length.parseIndirectResolved`, with the scanned headers
(last header per object number) standing in for the cross-reference table.

Later definitions of the same `(num, gen)` win (incremental updates): only the last
occurrence of each pair is shown unless `--all` is given.

**Long strings** (task 13.67c). Strings are rendered from their packed payload onto one
`String` (no byte list). In the text form a string of more than `stringShowMax` (65,536) bytes
shows its first `stringPrefixLen` (256) bytes, then ` … <N bytes>`; shorter strings print as
before. The JSON form always carries the whole string.

**JSON contract** (`--json`, consumed by `Tests/differential/objects.py`, task 1.11): one
line per indirect object, `{"num": N, "gen": G, "offset": O, "value": V}` or
`{"num": N, "gen": G, "offset": O, "error": "message"}`, then
`{"summary": {"objects": K, "errors": E}}`. `V` follows qpdf's JSON v2 conventions: strings
are `"b:<lowercase hex>"`, names `"/Name"` with `#xx` escapes, refs `"N G R"`, reals exact
decimal text with a `.`, streams `{"stream": {"dict": …, "length": L}}`.
-/

namespace SafePdf.Shell.Views.Objects

open SafePdf.Shell

/-! ## Discovery -/

/-- What parsing one discovered indirect object produced. -/
inductive Outcome where
  /-- The object parsed. -/
  | ok (io : IndirectObject)
  /-- `parseIndirectAt` failed. -/
  | err (e : Error)

/-- One `n g obj` header found by the scan. -/
structure Found where
  /-- Object number from the header tokens. -/
  num : Nat
  /-- Generation number from the header tokens. -/
  gen : Nat
  /-- Byte offset of the object-number token. -/
  offset : Nat
  /-- The parse result. -/
  outcome : Outcome

/-- The bytes of the keyword `obj`. -/
def objKeyword : List UInt8 := [111, 98, 106]

/-- Does `pat` occur in `bytes` at offset `i`? -/
def matchesAt (bytes : ByteArray) (i : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest => bytes[i]? == some b && matchesAt bytes (i + 1) rest

/-- First offset `≥ i` where `pat` occurs, searching at most `fuel` offsets. -/
def findFrom (bytes : ByteArray) (pat : List UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if i ≥ bytes.size then none
    else if matchesAt bytes i pat then some i
    else findFrom bytes pat fuel (i + 1)

/-- The bytes of the keyword `endstream`. -/
def endstreamKeyword : List UInt8 := [101, 110, 100, 115, 116, 114, 101, 97, 109]

/-- Where to resume after a failed object whose header ended at `p3` (reference, plain lexer;
`resumeAfterError` is the one the scan runs, `resumeAfterError_eq`). If the object is a stream
(`<< … >> stream`), its data must not be lexed (binary data with unbalanced `(` makes every lexer
attempt run to the end of the input, which is quadratic): resume after the next `endstream`, or
at the end of the input if there is none. Otherwise resume at `p3`. -/
def resumeAfterErrorRef (limits : Limits) (bytes : ByteArray) (p3 : Nat) : Nat :=
  match SafePdf.parseObjectAt limits bytes p3 with
  | .ok (.dict _, r) =>
    match Core.Lex.next bytes r with
    | .ok (some (.keyword kw, r2)) =>
      if kw == Core.ObjParse.kwStream then
        match findFrom bytes endstreamKeyword (bytes.size + 1) r2 with
        | some i => i + endstreamKeyword.length
        | none => bytes.size
      else p3
    | _ => p3
  | _ => p3

/-- `resumeAfterErrorRef` with the literal-end table (task 13.52): the object parse and the
token after it use `Core.ObjParse.parseObjectT` and `Core.Lex.nextT` once `armed`, so an
unterminated `(` after a failed header is not scanned to the end of the input again. -/
def resumeAfterError (limits : Limits) (bytes : ByteArray) (tb : Thunk (Core.Lex.LitTable bytes))
    (armed : Bool) (p3 : Nat) : Nat :=
  match (if armed then Core.ObjParse.parseObjectT limits bytes tb p3
         else SafePdf.parseObjectAt limits bytes p3) with
  | .ok (.dict _, r) =>
    match Core.Lex.nextA bytes tb armed r with
    | .ok (some (.keyword kw, r2)) =>
      if kw == Core.ObjParse.kwStream then
        match findFrom bytes endstreamKeyword (bytes.size + 1) r2 with
        | some i => i + endstreamKeyword.length
        | none => bytes.size
      else p3
    | _ => p3
  | _ => p3

/-- `resumeAfterError` is the reference, whatever the table and arming. -/
theorem resumeAfterError_eq (limits : Limits) (bytes : ByteArray)
    (tb : Thunk (Core.Lex.LitTable bytes)) (armed : Bool) (p3 : Nat) :
    resumeAfterError limits bytes tb armed p3 = resumeAfterErrorRef limits bytes p3 := by
  simp only [resumeAfterError, resumeAfterErrorRef, Core.ObjParse.parseObjectT_eq,
    SafePdf.parseObjectAt, Core.Lex.nextA_eq, ite_self]

/-- The `n g obj` header whose first token `tok` ends at `p1`: object number, generation and
the position after `obj`, lexing with `Core.Lex.nextA` (`header_eq`). -/
def header (bytes : ByteArray) (tb : Thunk (Core.Lex.LitTable bytes)) (armed : Bool)
    (tok : Token) (p1 : Nat) : Option (Nat × Nat × Nat) :=
  match tok with
  | .int n =>
    if n < 0 then none else
    match Core.Lex.nextA bytes tb armed p1 with
    | .ok (some (.int g, p2)) =>
      if g < 0 then none else
      match Core.Lex.nextA bytes tb armed p2 with
      | .ok (some (.keyword kw, p3)) =>
        if kw == objKeyword then some (n.toNat, g.toNat, p3) else none
      | _ => none
    | _ => none
  | _ => none

/-- `header` with the plain lexer (reference). -/
def headerRef (bytes : ByteArray) (tok : Token) (p1 : Nat) : Option (Nat × Nat × Nat) :=
  match tok with
  | .int n =>
    if n < 0 then none else
    match Core.Lex.next bytes p1 with
    | .ok (some (.int g, p2)) =>
      if g < 0 then none else
      match Core.Lex.next bytes p2 with
      | .ok (some (.keyword kw, p3)) =>
        if kw == objKeyword then some (n.toNat, g.toNat, p3) else none
      | _ => none
    | _ => none
  | _ => none

/-- `header` is the reference. -/
theorem header_eq (bytes : ByteArray) (tb : Thunk (Core.Lex.LitTable bytes)) (armed : Bool)
    (tok : Token) (p1 : Nat) : header bytes tb armed tok p1 = headerRef bytes tok p1 := by
  simp only [header, headerRef, Core.Lex.nextA_eq]

/-- `parseIndirectAt`, with the literal-end table once `armed` (`parseAt_eq`). -/
def parseAt (limits : Limits) (bytes : ByteArray) (tb : Thunk (Core.Lex.LitTable bytes))
    (armed : Bool) (start : Nat) : Except Error (IndirectObject × Nat) :=
  if armed then Core.ObjParse.parseIndirectT limits bytes tb start
  else SafePdf.parseIndirectAt limits bytes start

/-- `parseAt` is `parseIndirectAt`. -/
theorem parseAt_eq (limits : Limits) (bytes : ByteArray) (tb : Thunk (Core.Lex.LitTable bytes))
    (armed : Bool) (start : Nat) :
    parseAt limits bytes tb armed start = SafePdf.parseIndirectAt limits bytes start := by
  simp only [parseAt, Core.ObjParse.parseIndirectT_eq, SafePdf.parseIndirectAt, ite_self]

/-- The header scan before tasks 13.47 and 13.52, kept as the **reference** (`scan_eq`): plain
`Core.Lex.next`, a lexer error skips one byte, a failed object resumes per `resumeAfterErrorRef`.
A run of unterminated `(`, of malformed numbers (`++++…`) or of failed headers `1 0 obj (` costs
the rest of the input per element. -/
def scanRef (limits : Limits) (bytes : ByteArray) : Nat → Nat → Array Found → Array Found
  | 0, _, acc => acc
  | fuel + 1, pos, acc =>
    match Core.Lex.next bytes pos with
    | .error e => scanRef limits bytes fuel (max (e.offset + 1) (pos + 1)) acc
    | .ok none => acc
    | .ok (some (tok, p1)) =>
      let skip := max p1 (pos + 1)
      match headerRef bytes tok p1 with
      | none => scanRef limits bytes fuel skip acc
      | some (n, g, p3) =>
        let start := Core.Lex.skipWs bytes pos false
        match SafePdf.parseIndirectAt limits bytes start with
        | .ok (io, p4) =>
          scanRef limits bytes fuel (max p4 (pos + 1))
            (acc.push { num := n, gen := g, offset := start, outcome := .ok io })
        | .error e =>
          scanRef limits bytes fuel (max (resumeAfterErrorRef limits bytes p3) (pos + 1))
            (acc.push { num := n, gen := g, offset := start, outcome := .err e })

/-- `scanRef` spends one step on each of `c` positions that are `badNumber` errors there. -/
theorem scanRef_skip (limits : Limits) (bytes : ByteArray) :
    ∀ (c fuel k : Nat) (acc : Array Found),
      (∀ i, i < c → Core.Lex.next bytes (k + i) = .error ⟨k + i, .badNumber⟩) →
        scanRef limits bytes fuel k acc =
          if fuel ≤ c then acc else scanRef limits bytes (fuel - c) (k + c) acc
  | 0, fuel, k, acc, _ => by
    cases fuel with
    | zero => rfl
    | succ f => simp
  | c + 1, 0, k, acc, _ => by simp [scanRef]
  | c + 1, f + 1, k, acc, hb => by
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [scanRef, h0]
    simp only [Nat.max_self]
    rw [scanRef_skip limits bytes c f (k + 1) acc
      (fun i hi => by rw [show k + 1 + i = k + (i + 1) by omega]; exact hb (i + 1) (by omega))]
    simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right, Nat.add_right_comm k 1 c,
      Nat.add_assoc]

/-- Linear scan for `n g obj` headers from `pos`, with `fuel` steps (each advances at least
one byte). Equal to `scanRef` (`scan_eq`). Tokens are lexed with `Core.Lex.nextA`, armed by the
first unterminated literal string or failed object, with the literal-end table `tb`, so a run of
unterminated `(` (each one a lexer error that skips one byte) is not scanned to the end of the
input once per `(` (task 13.47), and once armed an object is parsed with the table too
(`parseAt`, `resumeAfterError`), so `1 0 obj (` repeated costs `O(1)` per header (task 13.52).
A `badNumber` error jumps over the rest of its malformed run (`Core.Lex.badEnd`, one step per
skipped position; task 13.52). -/
def scan (limits : Limits) (bytes : ByteArray) (tb : Thunk (Core.Lex.LitTable bytes))
    (armed : Bool) (fuel pos : Nat) (acc : Array Found) : Array Found :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    match Core.Lex.nextA bytes tb armed pos with
    | .error e =>
      let q := max (e.offset + 1) (pos + 1)
      if e.kind == .badNumber then
        let c := Core.Lex.badEnd bytes q - q
        if fuel ≤ c then acc else scan limits bytes tb armed (fuel - c) (q + c) acc
      else scan limits bytes tb (armed || e.kind == .unterminatedString) fuel q acc
    | .ok none => acc
    | .ok (some (tok, p1)) =>
      let skip := max p1 (pos + 1)
      match header bytes tb armed tok p1 with
      | none => scan limits bytes tb armed fuel skip acc
      | some (n, g, p3) =>
        let start := Core.Lex.skipWs bytes pos false
        match parseAt limits bytes tb armed start with
        | .ok (io, p4) =>
          scan limits bytes tb armed fuel (max p4 (pos + 1))
            (acc.push { num := n, gen := g, offset := start, outcome := .ok io })
        | .error e =>
          scan limits bytes tb true fuel (max (resumeAfterError limits bytes tb true p3) (pos + 1))
            (acc.push { num := n, gen := g, offset := start, outcome := .err e })
termination_by fuel

/-- **`scan` is the reference scan**, whatever the table and arming: the same headers, objects
and errors, in the same order. -/
theorem scan_eq (limits : Limits) (bytes : ByteArray) (tb : Thunk (Core.Lex.LitTable bytes)) :
    ∀ (armed : Bool) (fuel pos : Nat) (acc : Array Found),
      scan limits bytes tb armed fuel pos acc = scanRef limits bytes fuel pos acc := by
  intro armed fuel
  induction fuel using Nat.strongRecOn generalizing armed with
  | _ fuel ih =>
    intro pos acc
    cases fuel with
    | zero => rw [scan, scanRef]
    | succ fuel =>
      rw [scan, scanRef, Core.Lex.nextA_eq]
      split
      · rename_i e _
        simp only
        split
        · have hs := scanRef_skip limits bytes
            (Core.Lex.badEnd bytes (max (e.offset + 1) (pos + 1)) - max (e.offset + 1) (pos + 1))
            fuel (max (e.offset + 1) (pos + 1)) acc
            (fun i hi => Core.Lex.badEnd_bad bytes (max (e.offset + 1) (pos + 1))
              (max (e.offset + 1) (pos + 1) + i) (by omega) (by omega))
          rw [hs]
          split
          · rfl
          · exact ih _ (by omega) _ _ _
        · exact ih fuel (by omega) _ _ _
      · rfl
      · simp only [header_eq, parseAt_eq, resumeAfterError_eq]
        split
        · exact ih fuel (by omega) _ _ _
        · split
          · exact ih fuel (by omega) _ _ _
          · exact ih fuel (by omega) _ _ _

/-- A cross-reference substitute built from the scan: for each object number, the generation
and offset of its last header in file order, sorted by object number. -/
def headerTable (fs : Array Found) : Array (Nat × Nat × Nat) :=
  let indexed := (List.range fs.size).zip fs.toList
  -- Stable sort by object number; within a number, file order is kept.
  let sorted := indexed.mergeSort fun a b => a.2.num ≤ b.2.num
  let rec lasts : List (Nat × Found) → List (Nat × Nat × Nat)
    | [] => []
    | [a] => [(a.2.num, a.2.gen, a.2.offset)]
    | a :: b :: rest =>
      if a.2.num == b.2.num then lasts (b :: rest)
      else (a.2.num, a.2.gen, a.2.offset) :: lasts (b :: rest)
  (lasts sorted).toArray

/-- Lookup in a `headerTable` by binary search. -/
def tableLookup (t : Array (Nat × Nat × Nat)) (n : Nat) : Option Core.Xref.XrefEntry :=
  if t.isEmpty then none else
  match t.binSearch (n, 0, 0) (fun a b => a.1 < b.1) with
  | some (_, g, off) => some (.inUse off g)
  | none => none

/-- Re-parse an object that failed only because its stream `/Length` is indirect, resolving
the reference through the scanned header table (`Core.Xref.Length.parseIndirectResolved`). -/
def resolveFound (limits : Limits) (bytes : ByteArray) (t : Array (Nat × Nat × Nat))
    (f : Found) : Found :=
  match f.outcome with
  | .err (.unsupported what) =>
    if what == "indirect /Length" then
      match Core.Xref.Length.parseIndirectResolved (tableLookup t) limits bytes t.size f.offset
      with
      | .ok (io, _) => { f with outcome := .ok io }
      | .error e => { f with outcome := .err e }
    else f
  | _ => f

/-- All `n g obj` headers in `bytes`, in file order. Streams with an indirect `/Length` are
resolved in a second pass against the offsets of all headers found. -/
def discover (limits : Limits) (bytes : ByteArray) : Array Found :=
  let found := scan limits bytes (Core.Lex.LitTable.lazy bytes) false (bytes.size + 1) 0 #[]
  let t := headerTable found
  found.map (resolveFound limits bytes t)

/-- Keep only the last occurrence of each `(num, gen)`, preserving file order. -/
def lastOnly (fs : Array Found) : List Found :=
  let indexed := (List.range fs.size).zip fs.toList
  let key (p : Nat × Found) : Nat × Nat := (p.2.num, p.2.gen)
  -- Stable sort by key; within a key, file order is kept, so the last one is the winner.
  let sorted := indexed.mergeSort fun a b =>
    let (ka, kb) := (key a, key b)
    ka.1 < kb.1 || (ka.1 == kb.1 && ka.2 ≤ kb.2)
  let rec winners : List (Nat × Found) → List Nat
    | [] => []
    | [a] => [a.1]
    | a :: b :: rest =>
      if key a == key b then winners (b :: rest) else a.1 :: winners (b :: rest)
  let keep := (winners sorted).mergeSort (· ≤ ·)
  let rec pick : List Nat → List (Nat × Found) → List Found
    | [], _ => []
    | _, [] => []
    | k :: ks, (i, f) :: rest =>
      if k == i then f :: pick ks rest else pick (k :: ks) rest
  pick keep indexed

/-! ## Shared rendering -/

/-- Exact decimal text of `mantissa · 10^(-scale)`, always with a `.` and no exponent:
`⟨-35, 1⟩` → `-3.5`, `⟨5, 3⟩` → `0.005`, `⟨5, 0⟩` → `5.0`. -/
def decimalText (d : Decimal) : String :=
  let sign := if d.mantissa < 0 then "-" else ""
  let digits := toString d.mantissa.natAbs
  if d.scale == 0 then sign ++ digits ++ ".0"
  else
    let padded := padLeft (d.scale + 1) '0' digits
    let intLen := padded.length - d.scale
    sign ++ String.ofList (padded.toList.take intLen) ++ "." ++
      String.ofList (padded.toList.drop intLen)

/-- Two lowercase hex digits for a byte. -/
def hexByte (b : UInt8) : String :=
  (hexDigit (b.toNat / 16)).toString ++ (hexDigit (b.toNat % 16)).toString

/-- Lowercase hex of a byte list. -/
def hexText (bs : List UInt8) : String := String.join (bs.map hexByte)

/-- `acc` followed by the lowercase hex of the bytes `s[0], …, s[stop-1]`, pushed one digit at
a time onto one string (no byte list; task 13.67c). -/
def hexPush (acc : String) (s : ByteArray) (stop : Nat) : String :=
  s.foldl (fun a b => (a.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) acc 0
    stop

/-- Does a name byte need `#xx`? Outside 0x21–0x7E, a delimiter, or `#`. -/
def nameNeedsEscape (b : UInt8) : Bool :=
  b < 0x21 || b > 0x7E || "()<>[]{}/%#".toList.contains (Char.ofNat b.toNat)

/-- `/Name` with `#xx` (lowercase) escapes; always ASCII. -/
def nameText (n : Name) : String :=
  "/" ++ String.join (n.bytes.map fun b =>
    if nameNeedsEscape b then "#" ++ hexByte b else (Char.ofNat b.toNat).toString)

/-! ## JSON -/

mutual
/-- qpdf-JSON-v2-style encoding of a direct object. -/
def jsonValue : PdfObject → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int i => toString i
  | .real d => decimalText d
  | .string s => (hexPush "\"b:" s s.size).push '"'
  | .name n => jsonString (nameText n)
  | .ref n g => jsonString s!"{n} {g} R"
  | .array xs => "[" ++ ", ".intercalate (jsonItems xs) ++ "]"
  | .dict d => "{" ++ ", ".intercalate (jsonEntries d) ++ "}"

/-- Encoded array items. -/
def jsonItems : List PdfObject → List String
  | [] => []
  | x :: xs => jsonValue x :: jsonItems xs

/-- Encoded `"/Key": value` dictionary entries, in source order. -/
def jsonEntries : List (Name × PdfObject) → List String
  | [] => []
  | (k, v) :: rest => (jsonString (nameText k) ++ ": " ++ jsonValue v) :: jsonEntries rest
end

/-- Encoding of an indirect object's body. -/
def jsonBody : IndirectBody → String
  | .obj o => jsonValue o
  | .stream st =>
    jsonObject [("stream", jsonObject [("dict", jsonValue (.dict st.dict)),
                                       ("length", toString st.data.size)])]

/-- One JSON line for a discovered object. -/
def jsonLine (f : Found) : String :=
  let head := [("num", toString f.num), ("gen", toString f.gen), ("offset", toString f.offset)]
  match f.outcome with
  | .ok io => jsonObject (head ++ [("value", jsonBody io.body)])
  | .err e => jsonObject (head ++ [("error", jsonString (renderError e))])

/-- Bytes per chunk when a string's hex goes straight to the output (`hexEmit`). -/
def emitChunk : Nat := 65536

/-- Write the lowercase hex of `s` to `out` in chunks of `emitChunk` bytes, so a huge string
never becomes one `String` (task 13.67c). -/
def hexEmit (out : IO.FS.Stream) (s : ByteArray) : IO Unit := do
  for i in [0:s.size:emitChunk] do
    out.putStr (s.foldl (fun a b => (a.push (hexDigit (b.toNat / 16))).push
      (hexDigit (b.toNat % 16))) "" i (min s.size (i + emitChunk)))

mutual
/-- Write `jsonValue o` to `out` (the same text) without building it: strings go out in hex
chunks (`hexEmit`), arrays and dictionaries member by member. -/
def jsonEmit (out : IO.FS.Stream) : PdfObject → IO Unit
  | .string s => do out.putStr "\"b:"; hexEmit out s; out.putStr "\""
  | .array xs => do out.putStr "["; jsonEmitItems out true xs; out.putStr "]"
  | .dict d => do out.putStr "{"; jsonEmitEntries out true d; out.putStr "}"
  | o => out.putStr (jsonValue o)

/-- Write array items as `jsonItems` joined by `, ` (`first`: no separator before the
first). -/
def jsonEmitItems (out : IO.FS.Stream) (first : Bool) : List PdfObject → IO Unit
  | [] => pure ()
  | x :: xs => do
    if !first then out.putStr ", "
    jsonEmit out x
    jsonEmitItems out false xs

/-- Write dictionary entries as `jsonEntries` joined by `, `. -/
def jsonEmitEntries (out : IO.FS.Stream) (first : Bool) : List (Name × PdfObject) → IO Unit
  | [] => pure ()
  | (k, v) :: rest => do
    if !first then out.putStr ", "
    out.putStr (jsonString (nameText k) ++ ": ")
    jsonEmit out v
    jsonEmitEntries out false rest
end

/-- Write `jsonLine f` and a newline to `out`, the value through `jsonEmit` (task 13.67c: the
line of an object with a huge string is never built in memory). -/
def jsonLineEmit (out : IO.FS.Stream) (f : Found) : IO Unit := do
  match f.outcome with
  | .ok io =>
    out.putStr s!"\{\"num\": {f.num}, \"gen\": {f.gen}, \"offset\": {f.offset}, \"value\": "
    match io.body with
    | .obj o => jsonEmit out o
    | .stream st =>
      out.putStr "{\"stream\": {\"dict\": "
      jsonEmit out (.dict st.dict)
      out.putStr s!", \"length\": {st.data.size}}}"
    out.putStr "}\n"
  | .err _ => out.putStr (jsonLine f ++ "\n")

/-! ## Text -/

/-- Is every byte of `s[0], …, s[stop-1]` printable ASCII (0x20–0x7E)? -/
def printable (s : ByteArray) (stop : Nat) : Bool :=
  s.foldl (fun ok b => ok && 0x20 ≤ b && b ≤ 0x7E) true 0 stop

/-- Strings of more than this many bytes are shown by their first `stringPrefixLen` bytes and
their length (task 13.67c), so a huge string does not make a huge line; shorter strings are
shown in full. -/
def stringShowMax : Nat := 65536

/-- How many leading bytes of a string over `stringShowMax` are shown. -/
def stringPrefixLen : Nat := 256

/-- Display form of the bytes `s[0], …, s[stop-1]`: `(text)` (with `\`, `(`, `)`
backslash-escaped) when all are printable ASCII, else `<hex>`; built on one string. -/
def stringBody (s : ByteArray) (stop : Nat) : String :=
  if printable s stop then
    (s.foldl (fun acc b =>
      let c := Char.ofNat b.toNat
      if c == '(' || c == ')' || c == '\\' then (acc.push '\\').push c else acc.push c)
      "(" 0 stop).push ')'
  else (hexPush "<" s stop).push '>'

/-- Display form of a string: `stringBody` of the whole string up to `stringShowMax` bytes;
a longer one shows its first `stringPrefixLen` bytes followed by ` … <N bytes>`. -/
def stringText (s : ByteArray) : String :=
  if s.size ≤ stringShowMax then stringBody s s.size
  else stringBody s stringPrefixLen ++ s!" … <{s.size} bytes>"

/-- Single-line text of a scalar; `none` for arrays and dictionaries. -/
def scalarText : PdfObject → Option String
  | .null => some "null"
  | .bool b => some (if b then "true" else "false")
  | .int i => some (toString i)
  | .real d => some (decimalText d)
  | .string s => some (stringText s)
  | .name n => some (nameText n)
  | .ref n g => some s!"{n} {g} R"
  | .array _ | .dict _ => none

/-- Arrays of at most this many scalars print on one line. -/
def inlineArrayMax : Nat := 8

/-- Single-line text if the object is a scalar, an empty dictionary, or a short array of
scalars. -/
def inlineText : PdfObject → Option String
  | .array xs =>
    if xs.length ≤ inlineArrayMax then
      match xs.mapM scalarText with
      | some ss => some ("[" ++ " ".intercalate ss ++ "]")
      | none => none
    else none
  | .dict [] => some "<< >>"
  | o => scalarText o

/-- `n` spaces. -/
def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

mutual
/-- Indented lines for an object. -/
def textLines (ind : Nat) : PdfObject → List String
  | .array xs =>
    match inlineText (.array xs) with
    | some s => [spaces ind ++ s]
    | none => [spaces ind ++ "["] ++ textItems (ind + 2) xs ++ [spaces ind ++ "]"]
  | .dict d =>
    match inlineText (.dict d) with
    | some s => [spaces ind ++ s]
    | none => [spaces ind ++ "<<"] ++ textEntries (ind + 2) d ++ [spaces ind ++ ">>"]
  | o => [spaces ind ++ (scalarText o).getD ""]

/-- Lines for array items, one item after another. -/
def textItems (ind : Nat) : List PdfObject → List String
  | [] => []
  | x :: xs => textLines ind x ++ textItems ind xs

/-- Lines for dictionary entries, one key per line; a nested value that does not fit on the
key's line follows it, indented further. -/
def textEntries (ind : Nat) : List (Name × PdfObject) → List String
  | [] => []
  | (k, v) :: rest =>
    let here := match inlineText v with
      | some s => [spaces ind ++ nameText k ++ " " ++ s]
      | none => (spaces ind ++ nameText k) :: textLines (ind + 2) v
    here ++ textEntries ind rest
end

/-- Text block for one discovered object. -/
def textBlock (f : Found) : List String :=
  let head := s!"{f.num} {f.gen} obj @{f.offset}"
  match f.outcome with
  | .ok io =>
    match io.body with
    | .obj o => head :: textLines 2 o
    | .stream st => head :: textLines 2 (.dict st.dict) ++ [s!"  stream <{st.data.size} bytes>"]
  | .err e => [head, s!"  error: {renderError e}"]

/-! ## View -/

/-- Number of discovered objects that failed to parse. -/
def errorCount (fs : List Found) : Nat :=
  (fs.filter fun f => match f.outcome with | .err _ => true | .ok _ => false).length

/-- Decrypt a discovered object with the opened document's decryption state (task 4.3b):
strings and stream data of an encrypted file, as `OpenDoc.decrypt` does for `getObject` (the
encryption dictionary and cross-reference streams are left as stored). Unencrypted files, and
files that did not open, are shown as stored. A decryption failure becomes the object's
error. -/
def decryptFound (r : Except Error Document) (f : Found) : Found :=
  match r, f.outcome with
  | .ok doc, .ok io =>
    match doc.doc.decrypt f.num f.gen io.body with
    | .ok b => { f with outcome := .ok { io with body := b } }
    | .error e => { f with outcome := .err e }
  | _, _ => f

/-- The `objects` view. -/
def view : View where
  name := "objects"
  description := "pretty-printed tree of every indirect object (linear scan; --all keeps \
    superseded definitions)"
  run cfg i := do
    let found := (discover cfg.limits i.bytes).map (decryptFound i.result)
    let shown := if cfg.all then found.toList else lastOnly found
    let errs := errorCount shown
    let ok := shown.length - errs
    if cfg.json then
      let out ← IO.getStdout
      for f in shown do jsonLineEmit out f
      IO.println (jsonObject [("summary", jsonObject [("objects", toString ok),
                                                      ("errors", toString errs)])])
    else
      for f in shown do
        (textBlock f).forM IO.println
      IO.println s!"objects: {ok} found, {errs} errors"

end SafePdf.Shell.Views.Objects
