import SafePdf.Core.ObjParse

/-!
# Content-stream tokenizer (Plan.md §6 Phase 5, §3 rule 2, §4 S3)

Splits a (decoded) content stream into operators with their operands (ISO 32000-2 §7.8.2,
§8.2, Annex A), for the interpreter `Core.Content.Interp` (task 5.2a). Tokens come from the
strict lexer `Core.Lex.next`; array and dictionary operands (`TJ`, `d`, `BDC`, `DP`, inline
image parameters) are parsed with the object parser `Core.ObjParse.parseObjTok`. An operator
is any `Token.keyword` other than `true`, `false`, `null`.

## Design decisions

* **Never fails** (M5). Recovery rules, each counted as one warning:
  - a lexer error skips to the next whitespace after the offending token and drops the
    pending operands; an *unterminated* literal or hex string ends the stream (the lexer has
    already scanned to the end of input, so resuming inside it would make the scan quadratic);
  - a malformed array/dictionary operand drops the pending operands and resumes at the
    offending token (or just after the opening bracket when the error carries no offset), so
    an unterminated `[ … ` before `TJ` loses only that operator;
  - a stray `]`, `>>`, `{`, `}` is dropped;
  - operands left at the end of the stream are dropped.
* **Inline images** (§8.9.7): after `BI` the parameter dictionary is read token by token up
  to `ID`; the data starts after the single whitespace byte following `ID`. Its end is found
  (1) from `/L` or `/Length` when that many bytes are followed (after whitespace) by `EI`, else
  (2) by a **byte scan** (never lexing binary data) for `EI` preceded by whitespace and followed
  by whitespace, a delimiter or the end of input. The whitespace byte before `EI` is not data.
  The dictionary's abbreviations are expanded (`expandInline`, task 5.2b: keys of Table 91,
  filter and colour-space names of Tables 92–93). Before the scan, an **unfiltered** image's
  exact length `H · ⌈W · comps · BPC / 8⌉` is tried (`rawLength`), so binary samples that
  happen to contain ` EI ` are not cut short. One `Op` named `BI` carries the expanded
  dictionary as its single operand and the raw (still encoded) data in `Op.data`. A malformed dictionary skips to
  the `EI` (warning); a missing `EI` takes the data to the end of input (warning).
* **Termination and bounds.** `run` recurses on `bytes.size - pos`; every step moves to
  `jumpPos size pos target = max (pos + 1) (min target size)`, so progress is by construction,
  never assumed from the step's own arithmetic. Each step emits at most one `Op`, hence
  `tokenize_ops_le : ops.size ≤ bytes.size`. The count is also capped at
  `Limits.maxOpsPerPage` (`tokenize_ops_le_max`); reaching the cap stops with
  `truncated = true` and a warning.
* **Unclosed brackets** (task 13.29). After an operand nesting deeper than
  `Limits.maxObjectDepth` the tokenizer resumes just after its opening bracket, so the reference
  step (`step`, `runRef`) re-parses input like `[1 [1 [1 …` `maxObjectDepth` levels deep from
  every bracket: `O(maxObjectDepth · n)` token reads (7–18 µs per `[ ` at the default 256).
  `stepK`/`runK` give the same result (operators, operands, offsets, warnings, truncation) in
  linear time: the failed parse leaves a continuation (`Cont`) from which the next bracket's
  parse is resumed instead of restarted (`operand`, see the section doc before `Parent`). Proven
  equal (task 13.34): `Spec.ContentTokenize` (`tokenize_eq_tokenizeRef`, from the simulation
  `go_sim` of the frame machine against `ObjParse.parseArray`/`parseDict`); the samples below
  stay as smoke tests.
* **Unterminated strings in inline image dictionaries** (task 13.47). A failed inline image
  dictionary resumes after the next `EI`, so a dictionary that fails on an unterminated `(` used
  to scan to the end of the stream once per `BI` (`BI ( EI` repeated: quadratic). `run` is
  `runKT`, which reads inline image dictionaries with `inlineDictT` (`Lex.nextT` and
  `ObjParse.parseObjTokT`: an unterminated `(` is answered from a literal-end table built at
  most once per stream). Proven equal: `runKT_eq` (`run_eq_runK`), from `inlineDictT_eq`,
  `inlineImageT_eq`, `stepTokT_eq`, `stepKT_eq`. Elsewhere an unterminated string already ends
  the stream (above), so the other lexer calls are unchanged.
-/

namespace SafePdf.Core.Content

open SafePdf

/-- One content-stream operator with its operands (in source order). For `BI` the single
operand is the inline image dictionary and `data` holds the raw image bytes. -/
structure Op where
  /-- Operands, in source order. -/
  operands : List PdfObject
  /-- The operator keyword's bytes (`re`, `Tj`, `BI`, …). -/
  op : List UInt8
  /-- Byte offset of the operator keyword in the content stream. -/
  offset : Nat
  /-- Inline image data (`BI` only); empty otherwise. -/
  data : ByteArray := ByteArray.empty

instance : Inhabited Op := ⟨⟨[], [], 0, ByteArray.empty⟩⟩

/-- Result of tokenizing a content stream. -/
structure TokResult where
  /-- The operators, in source order. -/
  ops : Array Op
  /-- Number of recovered malformations (see the module doc). -/
  warnings : Nat
  /-- Whether tokenizing stopped at `Limits.maxOpsPerPage`. -/
  truncated : Bool

instance : Inhabited TokResult := ⟨⟨#[], 0, false⟩⟩

namespace Ops

/-- Bytes of the operator `BI`. -/
def kwBI : List UInt8 := [66, 73]

/-- Bytes of the keyword `ID`. -/
def kwID : List UInt8 := [73, 68]

/-- The name `/L` (inline-image abbreviation of `/Length`). -/
def nameL : Name := ⟨[76]⟩

/-- The next position of a step: `target` clamped into `(pos, size]`. -/
def jumpPos (size pos target : Nat) : Nat := max (pos + 1) (min target size)

/-- `jumpPos` always makes progress. -/
theorem lt_jumpPos (size pos target : Nat) : pos < jumpPos size pos target := by
  unfold jumpPos; omega

/-- `jumpPos` stays within the input when the step started inside it. -/
theorem jumpPos_le {size pos : Nat} (target : Nat) (h : pos < size) :
    jumpPos size pos target ≤ size := by
  unfold jumpPos; omega

/-- `jumpPos` is the target itself when the target is a valid next position. -/
theorem jumpPos_eq {size pos target : Nat} (h1 : pos < target) (h2 : target ≤ size) :
    jumpPos size pos target = target := by
  unfold jumpPos; omega

/-- The first whitespace position at or after `p` (or `bytes.size`). -/
def skipToWs (bytes : ByteArray) (p : Nat) : Nat :=
  if h : p < bytes.size then
    if Lex.isWhite bytes[p] then p else skipToWs bytes (p + 1)
  else p
termination_by bytes.size - p

/-- The first non-whitespace position at or after `p` (no comment handling: used between
inline image data and `EI` only). -/
def skipWhite (bytes : ByteArray) (p : Nat) : Nat :=
  if h : p < bytes.size then
    if Lex.isWhite bytes[p] then skipWhite bytes (p + 1) else p
  else p
termination_by bytes.size - p

/-- Whether `EI` starts at `p` and is followed by whitespace, a delimiter or the end. -/
def isEIAt (bytes : ByteArray) (p : Nat) : Bool :=
  bytes[p]? == some 69 && bytes[p + 1]? == some 73 &&
    (match bytes[p + 2]? with
     | none => true
     | some b => Lex.isWhite b || Lex.isDelim b)

/-- Byte scan from `i` for an `EI` that ends inline image data: preceded by whitespace and
satisfying `isEIAt`. Returns the position of the `E`. -/
def findEI (bytes : ByteArray) (i : Nat) : Option Nat :=
  if h : i + 1 < bytes.size then
    if 1 ≤ i && (match bytes[i - 1]? with | some b => Lex.isWhite b | none => false) &&
        isEIAt bytes i then some i
    else findEI bytes (i + 1)
  else none
termination_by bytes.size - i

/-- A nonnegative integer value of `/L` or `/Length` in an inline image dictionary. -/
def inlineLength (d : Dict) : Option Nat :=
  let v := match Dict.get? d nameL with
    | some v => some v
    | none => Dict.get? d ObjParse.nameLength
  match v with
  | some (.int n) => if 0 ≤ n then some n.toNat else none
  | _ => none

/-! ### Inline image abbreviations (ISO 32000-2 §8.9.7, Tables 91–93) -/

/-- Key abbreviations of inline image dictionaries (Table 91), abbreviation first. -/
def keyAbbrevs : List (String × String) :=
  [("BPC", "BitsPerComponent"), ("CS", "ColorSpace"), ("D", "Decode"), ("DP", "DecodeParms"),
   ("F", "Filter"), ("H", "Height"), ("IM", "ImageMask"), ("I", "Interpolate"),
   ("W", "Width"), ("L", "Length")]

/-- Filter-name abbreviations (Table 93). -/
def filterAbbrevs : List (String × String) :=
  [("AHx", "ASCIIHexDecode"), ("A85", "ASCII85Decode"), ("LZW", "LZWDecode"),
   ("Fl", "FlateDecode"), ("RL", "RunLengthDecode"), ("CCF", "CCITTFaxDecode"),
   ("DCT", "DCTDecode")]

/-- Colour-space abbreviations (Table 92). -/
def csAbbrevs : List (String × String) :=
  [("G", "DeviceGray"), ("RGB", "DeviceRGB"), ("CMYK", "DeviceCMYK"), ("I", "Indexed")]

/-- Expand a name through an abbreviation table (unknown names are kept). -/
def expandName (tbl : List (String × String)) (n : Name) : Name :=
  match tbl.find? (fun (a, _) => Name.ofString a == n) with
  | some (_, full) => Name.ofString full
  | none => n

/-- Expand a `/Filter` value: a name or an array of names. -/
def expandFilter : PdfObject → PdfObject
  | .name n => .name (expandName filterAbbrevs n)
  | .array xs => .array (xs.map fun
      | .name n => .name (expandName filterAbbrevs n)
      | o => o)
  | o => o

/-- Expand a `/ColorSpace` value: a name, or an `[/I base hival lookup]` array whose family
and base may be abbreviated. Other names (resource names) are kept. -/
def expandCS : PdfObject → PdfObject
  | .name n => .name (expandName csAbbrevs n)
  | .array (.name f :: .name b :: rest) =>
    .array (.name (expandName csAbbrevs f) :: .name (expandName csAbbrevs b) :: rest)
  | .array (.name f :: rest) => .array (.name (expandName csAbbrevs f) :: rest)
  | o => o

/-- **Abbreviation expansion** of an inline image dictionary (§8.9.7): keys of Table 91, and
the values of `/Filter` (Table 93) and `/ColorSpace` (Table 92). An abbreviated key whose
full form is already present is dropped (the first occurrence wins, as for `Dict.get?`). -/
def expandInline (d : Dict) : Dict :=
  -- `seen` mirrors the keys of the accumulator, so the membership test is `O(log n)` (an
  -- `acc.find?` scan made a dictionary of `n` keys quadratic).
  let step (st : Dict × ObjParse.KeySet) (kv : Name × PdfObject) : Dict × ObjParse.KeySet :=
    let k := expandName keyAbbrevs kv.1
    if st.2.contains k.bytes then st
    else
      let v :=
        if k == Name.ofString "Filter" then expandFilter kv.2
        else if k == Name.ofString "ColorSpace" then expandCS kv.2
        else kv.2
      ((k, v) :: st.1, st.2.insert k.bytes)
  ((d.foldl step ([], ∅)).1).reverse

/-- Components per sample of an (expanded) inline image colour space, when known without
resources: device spaces and `Indexed`. -/
def inlineComps : Option PdfObject → Option Nat
  | some (.name n) =>
    if n == Name.ofString "DeviceGray" then some 1
    else if n == Name.ofString "DeviceRGB" then some 3
    else if n == Name.ofString "DeviceCMYK" then some 4
    else none
  | some (.array (.name f :: _)) => if f == Name.ofString "Indexed" then some 1 else none
  | _ => none

/-- A positive integer entry. -/
def posNat? (o : Option PdfObject) : Option Nat :=
  match o with
  | some (.int n) => if 0 < n then some n.toNat else none
  | _ => none

/-- **Filter-aware length**: the exact data length of an unfiltered inline image (no
`/Filter`), `Height · ⌈Width · comps · BitsPerComponent / 8⌉` (§8.9.5.1: rows are padded to
whole bytes); an image mask has one 1-bit component. `none` when filtered or unknown. -/
def rawLength (d : Dict) : Option Nat :=
  if (Dict.get? d (Name.ofString "Filter")).isSome then none
  else
    match posNat? (Dict.get? d (Name.ofString "Width")),
        posNat? (Dict.get? d (Name.ofString "Height")) with
    | some w, some h =>
      let mask := Dict.get? d (Name.ofString "ImageMask") == some (.bool true)
      let cb : Option (Nat × Nat) :=
        if mask then some (1, 1)
        else
          match inlineComps (Dict.get? d (Name.ofString "ColorSpace")),
              posNat? (Dict.get? d (Name.ofString "BitsPerComponent")) with
          | some c, some b => some (c, b)
          | _, _ => none
      cb.map fun (c, b) => h * ((w * c * b + 7) / 8)
    | _, _ => none

/-- Data of length `l` from `start` is followed (after whitespace) by `EI`. -/
def endAfter (bytes : ByteArray) (start l : Nat) : Option (Nat × Nat) :=
  if start + l ≤ bytes.size then
    let p := skipWhite bytes (start + l)
    if isEIAt bytes p then some (start + l, p + 2) else none
  else none

/-- End of inline image data starting at `start`: `(dataEnd, positionAfterEI)`. Tried in
order: `/L` or `/Length`; the computed length of an unfiltered image (`rawLength`); a byte
scan for `EI`. -/
def imageEnd (bytes : ByteArray) (d : Dict) (start : Nat) : Option (Nat × Nat) :=
  let viaLen : Option (Nat × Nat) :=
    match inlineLength d with
    | some l => endAfter bytes start l
    | none => none
  let viaRaw : Option (Nat × Nat) :=
    match viaLen with
    | some r => some r
    | none =>
      match rawLength d with
      | some l => endAfter bytes start l
      | none => none
  match viaRaw with
  | some r => some r
  | none =>
    match findEI bytes start with
    | some i => some (max start (i - 1), i + 2)
    | none => none

/-- The inline image dictionary from `pos` up to and including the keyword `ID`, onto the
reversed accumulator `acc` (`seen` mirrors its keys, so the duplicate test is `O(log n)`;
`ObjParse.hasKey` is the specification); `none` if malformed (non-name key, duplicate key, bad value,
lexer error, end of input). -/
def inlineDict (fuel : Nat) (bytes : ByteArray) (pos : Nat) (acc : Dict)
    (seen : ObjParse.KeySet) :
    Option (Dict × Nat) :=
  match _h : Lex.next bytes pos with
  | .ok (some (.keyword kw, q)) => if kw = kwID then some (acc.reverse, q) else none
  | .ok (some (.name k, q)) =>
    if seen.contains k.bytes then none
    else
      match Lex.next bytes q with
      | .ok (some (t2, q2)) =>
        match ObjParse.parseObjTok fuel bytes q t2 q2 with
        | .ok (v, r) => if _hr : pos < r then inlineDict fuel bytes r ((k, v) :: acc) (seen.insert k.bytes) else none
        | .error _ => none
      | _ => none
  | _ => none
termination_by bytes.size - pos
decreasing_by have := Lex.next_pos bytes pos _ _ _h; omega

/-- What one tokenizer step produced: the target of the next position (clamped by
`jumpPos`), the new reversed operand stack, an emitted operator, and warnings. -/
structure StepOut where
  /-- Where to continue (before clamping). -/
  next : Nat
  /-- Pending operands, newest first. -/
  stack : List PdfObject
  /-- The operator completed by this step, if any. -/
  emit : Option Op
  /-- Warnings raised by this step. -/
  warn : Nat

/-- Inline image after the `BI` keyword that started at `pos` and ended at `q`. -/
def inlineImage (limits : Limits) (bytes : ByteArray) (pos q : Nat) (stk : List PdfObject) :
    StepOut :=
  let off := ObjParse.tokStart bytes pos
  let w0 := if stk.isEmpty then 0 else 1
  match inlineDict limits.maxObjectDepth bytes q [] ∅ with
  | some (d0, r) =>
    let d := expandInline d0
    let start := match bytes[r]? with
      | some b => if Lex.isWhite b then r + 1 else r
      | none => r
    match imageEnd bytes d start with
    | some (dataEnd, after) =>
      ⟨after, [], some ⟨[.dict d], kwBI, off, bytes.extract start dataEnd⟩, w0⟩
    | none =>
      ⟨bytes.size, [], some ⟨[.dict d], kwBI, off, bytes.extract start bytes.size⟩, w0 + 1⟩
  | none =>
    match findEI bytes q with
    | some i => ⟨i + 2, [], none, w0 + 1⟩
    | none => ⟨bytes.size, [], none, w0 + 1⟩

/-- Where to resume after a malformed array/dictionary operand whose opening token ended at
`q`: the offending token if the error carries an offset beyond `q`, else `q`. -/
def resumeAfter (q : Nat) (e : Error) : Nat :=
  match e with
  | .malformed off _ => max q off
  | _ => q

/-- The tokenizer's action on the token `t` lexed from `pos` and ending at `q`, with pending
operands `stk` (newest first). An array or dictionary operand is parsed from scratch here
(`ObjParse.parseObjTok`); `stepK` replaces that case by `operand`. -/
def stepTok (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (t : Token) (q : Nat) : StepOut :=
  match t with
  | .keyword kw =>
    match ObjParse.keywordObj kw with
    | some o => ⟨q, o :: stk, none, 0⟩
    | none =>
      if kw = kwBI then inlineImage limits bytes pos q stk
      else ⟨q, [], some ⟨stk.reverse, kw, ObjParse.tokStart bytes pos, ByteArray.empty⟩, 0⟩
  | .int n => ⟨q, .int n :: stk, none, 0⟩
  | .real d => ⟨q, .real d :: stk, none, 0⟩
  | .litString s => ⟨q, .string s :: stk, none, 0⟩
  | .hexString s => ⟨q, .string s :: stk, none, 0⟩
  | .name n => ⟨q, .name n :: stk, none, 0⟩
  | .arrayOpen | .dictOpen =>
    match ObjParse.parseObjTok limits.maxObjectDepth bytes pos t q with
    | .ok (o, r) => ⟨r, o :: stk, none, 0⟩
    | .error e => ⟨resumeAfter q e, [], none, 1⟩
  | .arrayClose | .dictClose | .braceOpen | .braceClose => ⟨q, stk, none, 1⟩

/-- The step after a lexer error at `pos`: an unterminated string ends the stream, any other
error skips to the next whitespace. -/
def lexErrStep (bytes : ByteArray) (pos : Nat) (e : LexError) : StepOut :=
  if e.kind = .unterminatedString || e.kind = .unterminatedHexString then
    ⟨bytes.size, [], none, 1⟩
  else ⟨skipToWs bytes (max (pos + 1) (e.offset + 1)), [], none, 1⟩

/-- One tokenizer step at `pos` with pending operands `stk` (newest first); `none` at the end
of input. **Reference** step: every array or dictionary operand is parsed from scratch, so a
run of unclosed brackets is re-parsed `Limits.maxObjectDepth` levels deep from each of them
(the specification `stepK` is proven equal to: `Spec/ContentTokenize.lean`). -/
def step (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject) :
    Option StepOut :=
  match Lex.next bytes pos with
  | .error e => some (lexErrStep bytes pos e)
  | .ok none => none
  | .ok (some (t, q)) => some (stepTok limits bytes pos stk t q)

/-! ### Resumable operand parse (task 13.29)

`ObjParse.parseObjTok` with depth fuel `F` fails on an operand nesting deeper than `F`; the
tokenizer then resumes just after the operand's opening bracket `b₀`, and the next bracket it
parses is again `F` levels deep: `[ [ [ …` costs `F` token reads per bracket. But the parse of
the bracket `b₁` one level down, with fuel `F`, repeats step for step what the failed parse did
inside `b₁` with fuel `F - 1`, up to the bracket `b_F` that ran out of fuel (no bracket
`F - 1` levels below `b₁` was opened before it, or it would have failed there). So the failed
parse leaves a **continuation** `Cont`: the open frames `b₁ … b_{F-1}` (members read so far,
for a dictionary its key set and the key being read) and the pending bracket `b_F`. When the
tokenizer reaches `b₁` again (after reading `b₀`'s earlier members as plain operands),
`operand` resumes from it instead of starting over: open `b_F`, then go on reading. A parse
depends only on the bracket's position and `F`, so the continuation is valid however the
tokenizer reaches `b₁`; it is matched by the token's end position and kind.

The machine `go` reads exactly the tokens `parseArray`/`parseDict` read, with the same members
and the same errors (offsets included), the frames kept in a deque (`FrameDeque`) so that
dropping the outermost one is cheap. A parse that does not run out of depth still goes through
`ObjParse.parseObjTok` (`operand`), so inputs that nest within the limit take the reference
path unchanged. -/

/-- An open array or dictionary below the frame being read: its opening bracket's end `q`, its
members so far (newest first), and for a dictionary its key set and the key whose value is the
frame above. -/
inductive Parent where
  /-- An array. -/
  | arr (q : Nat) (acc : List PdfObject)
  /-- A dictionary whose value for `key` is being read. -/
  | dict (q : Nat) (acc : List (Name × PdfObject)) (seen : ObjParse.KeySet) (key : Name)

/-- The innermost open frame: as `Parent`, but a dictionary is between entries. -/
inductive Cur where
  /-- An array. -/
  | arr (q : Nat) (acc : List PdfObject)
  /-- A dictionary. -/
  | dict (q : Nat) (acc : List (Name × PdfObject)) (seen : ObjParse.KeySet)

/-- A fresh frame for the bracket ending at `q`. -/
def Cur.new (isDict : Bool) (q : Nat) : Cur := if isDict then .dict q [] ∅ else .arr q []

/-- The frame below, after its member (array) or value (dictionary) `o` was read. -/
def Parent.fill : Parent → PdfObject → Cur
  | .arr q acc, o => .arr q (o :: acc)
  | .dict q acc seen k, o => .dict q ((k, o) :: acc) (seen.insert k.bytes)

/-- Kind (`true` for a dictionary) and bracket end of a frame. -/
def Parent.id : Parent → Bool × Nat
  | .arr q _ => (false, q)
  | .dict q _ _ _ => (true, q)

/-- The open frames below the innermost one: `front` outermost first, `back` innermost first,
`size` their number. A banker's deque: taking from an empty side first moves half of the other
side over, so pushing and popping at the inner end and dropping at the outer end are amortized
`O(1)`. -/
structure FrameDeque where
  /-- Outer frames, outermost first. -/
  front : List Parent
  /-- Inner frames, innermost first. -/
  back : List Parent
  /-- Number of frames. -/
  size : Nat

/-- No open frame. -/
def FrameDeque.empty : FrameDeque := ⟨[], [], 0⟩

/-- Push an innermost frame. -/
def FrameDeque.pushInner (d : FrameDeque) (p : Parent) : FrameDeque :=
  ⟨d.front, p :: d.back, d.size + 1⟩

/-- Pop the innermost frame. -/
def FrameDeque.popInner (d : FrameDeque) : Option (Parent × FrameDeque) :=
  match d.back with
  | p :: bs => some (p, ⟨d.front, bs, d.size - 1⟩)
  | [] =>
    let k := d.front.length / 2
    match (d.front.drop k).reverse with
    | p :: bs => some (p, ⟨d.front.take k, bs, d.size - 1⟩)
    | [] => none

/-- Make `front` non-empty when some frame is open. -/
def FrameDeque.norm (d : FrameDeque) : FrameDeque :=
  match d.front with
  | [] =>
    let k := d.back.length / 2
    ⟨(d.back.drop k).reverse, d.back.take k, d.size⟩
  | _ => d

/-- Drop the outermost frame (normalized: `front` non-empty when a frame is left). -/
def FrameDeque.dropOuter (d : FrameDeque) : FrameDeque :=
  match d.norm with
  | ⟨_ :: fs, bs, n⟩ => FrameDeque.norm ⟨fs, bs, n - 1⟩
  | d' => d'

/-- What the failed parse leaves (see the section doc): the open frames `ps` from the bracket
`b₁` (outermost) up, and the bracket `b_F` (kind `pendDict`, ending at `pendQ`) that was being
opened; `root` is `b₁`'s kind and end (the pending bracket's when no frame is open). -/
structure Cont where
  /-- Open frames, `b₁` outermost. -/
  ps : FrameDeque
  /-- Whether the pending bracket is `<<`. -/
  pendDict : Bool
  /-- End of the pending bracket. -/
  pendQ : Nat
  /-- Kind and end of the bracket the continuation parses. -/
  root : Bool × Nat

/-- The continuation after the frame `cur` (with the frames `ps` below it) failed to open the
bracket (kind `isDict`, ending at `q`): the outermost frame dropped. -/
def mkCont (ps : FrameDeque) (cur : Parent) (isDict : Bool) (q : Nat) : Cont :=
  let d := (ps.pushInner cur).dropOuter
  let root := match d.front with
    | p :: _ => p.id
    | [] => (isDict, q)
  ⟨d, isDict, q, root⟩

/-- Outcome of the resumable parse: the object and the position after it, an error (as
`parseObjTok` reports it), or the depth limit with the continuation. -/
inductive POut where
  /-- The object and the position after its last token. -/
  | ok (o : PdfObject) (r : Nat)
  /-- A malformation, as `ObjParse.parseObjTok` reports it. -/
  | err (e : Error)
  /-- Too deep (`Error.limitExceeded .objectDepth`), with the continuation. -/
  | deep (k : Cont)

/-- The resumable parse machine, reading at `pos` in the innermost frame `cur` with the frames
`ps` below it, fuel `F` for the bottom frame (a bracket opens while fewer than `F` frames are
open). Each step reads the tokens `ObjParse.parseArray`/`parseDict` read; scalar members go
through `ObjParse.parseObjTok` (whose fuel only matters for brackets). -/
def go (F : Nat) (bytes : ByteArray) (pos : Nat) (cur : Cur) (ps : FrameDeque) : POut :=
  match cur with
  | .arr q0 acc =>
    match _h : Lex.next bytes pos with
    | .error e => .err (ObjParse.lexErr e)
    | .ok none => .err (.malformed pos "unterminated array")
    | .ok (some (t, q)) =>
      match t with
      | .arrayClose =>
        match ps.popInner with
        | none => .ok (.array acc.reverse) q
        | some (p, ps') => go F bytes q (p.fill (.array acc.reverse)) ps'
      | .arrayOpen =>
        if ps.size + 1 < F then go F bytes q (.arr q []) (ps.pushInner (.arr q0 acc))
        else .deep (mkCont ps (.arr q0 acc) false q)
      | .dictOpen =>
        if ps.size + 1 < F then go F bytes q (.dict q [] ∅) (ps.pushInner (.arr q0 acc))
        else .deep (mkCont ps (.arr q0 acc) true q)
      | _ =>
        match ObjParse.parseObjTok 0 bytes pos t q with
        | .error e => .err e
        | .ok (o, r) =>
          if _hr : pos < r then go F bytes r (.arr q0 (o :: acc)) ps
          else .err (.malformed pos "internal: no progress")
  | .dict q0 acc seen =>
    match _h : Lex.next bytes pos with
    | .error e => .err (ObjParse.lexErr e)
    | .ok none => .err (.malformed pos "unterminated dictionary")
    | .ok (some (t, q)) =>
      match t with
      | .dictClose =>
        match ps.popInner with
        | none => .ok (.dict acc.reverse) q
        | some (p, ps') => go F bytes q (p.fill (.dict acc.reverse)) ps'
      | .name k =>
        if seen.contains k.bytes then .err (ObjParse.errAt bytes pos "duplicate dictionary key")
        else
          match _h2 : Lex.next bytes q with
          | .error e => .err (ObjParse.lexErr e)
          | .ok none => .err (.malformed q "unterminated dictionary")
          | .ok (some (t2, q2)) =>
            match t2 with
            | .arrayOpen =>
              if ps.size + 1 < F then
                go F bytes q2 (.arr q2 []) (ps.pushInner (.dict q0 acc seen k))
              else .deep (mkCont ps (.dict q0 acc seen k) false q2)
            | .dictOpen =>
              if ps.size + 1 < F then
                go F bytes q2 (.dict q2 [] ∅) (ps.pushInner (.dict q0 acc seen k))
              else .deep (mkCont ps (.dict q0 acc seen k) true q2)
            | _ =>
              match ObjParse.parseObjTok 0 bytes q t2 q2 with
              | .error e => .err e
              | .ok (v, r) =>
                if _hr : pos < r then
                  go F bytes r (.dict q0 ((k, v) :: acc) (seen.insert k.bytes)) ps
                else .err (.malformed pos "internal: no progress")
      | _ => .err (ObjParse.errAt bytes pos "dictionary key is not a name")
termination_by bytes.size - pos
decreasing_by
  all_goals
    have := Lex.next_pos bytes pos _ _ _h
    first
      | omega
      | (have := Lex.next_pos bytes q _ _ _h2
         omega)

/-- Open the bracket (kind `isDict`, ending at `q`) above the frames `ps`, then run `go`. -/
def openAt (F : Nat) (bytes : ByteArray) (ps : FrameDeque) (isDict : Bool) (q : Nat) : POut :=
  if ps.size < F then go F bytes q (Cur.new isDict q) ps
  else .err (.limitExceeded .objectDepth)

/-- An array or dictionary operand whose opening token `t` (`[` when `isDict` is false, else
`<<`) was lexed from `pos` and ends at `q`, with fuel `Limits.maxObjectDepth`, given the
continuation `k` of an earlier depth failure: resumed from `k` when `k` is for this bracket,
else parsed by `ObjParse.parseObjTok` (on a depth failure, the machine is run once more from
the bracket to obtain the continuation). Returns `parseObjTok`'s result and the continuation
to keep. -/
def operand (limits : Limits) (bytes : ByteArray) (pos : Nat) (t : Token) (q : Nat)
    (isDict : Bool) (k : Option Cont) : Except Error (PdfObject × Nat) × Option Cont :=
  let F := limits.maxObjectDepth
  let fresh (k : Option Cont) : Except Error (PdfObject × Nat) × Option Cont :=
    match ObjParse.parseObjTok F bytes pos t q with
    | .error (.limitExceeded .objectDepth) =>
      match openAt F bytes .empty isDict q with
      | .deep c => (.error (.limitExceeded .objectDepth), some c)
      | _ => (.error (.limitExceeded .objectDepth), k)
    | r => (r, k)
  match k with
  | some c =>
    if c.root == (isDict, q) then
      match openAt F bytes c.ps c.pendDict c.pendQ with
      | .ok o r => (.ok (o, r), none)
      | .err e => (.error e, none)
      | .deep c' => (.error (.limitExceeded .objectDepth), some c')
    else fresh k
  | none => fresh none

/-- One tokenizer step at `pos` with pending operands `stk` (newest first) and the continuation
`k` of the last depth failure (`operand`); `none` at the end of input. Equal to `step` but for
the cost of unclosed brackets. -/
def stepK (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (k : Option Cont) : Option (StepOut × Option Cont) :=
  match Lex.next bytes pos with
  | .error e => some (lexErrStep bytes pos e, k)
  | .ok none => none
  | .ok (some (t, q)) =>
    match t with
    | .arrayOpen | .dictOpen =>
      match operand limits bytes pos t q (t == .dictOpen) k with
      | (.ok (o, r), k') => some (⟨r, o :: stk, none, 0⟩, k')
      | (.error e, k') => some (⟨resumeAfter q e, [], none, 1⟩, k')
    | _ => some (stepTok limits bytes pos stk t q, k)

/-- Append an optional operator. -/
def pushOpt (ops : Array Op) : Option Op → Array Op
  | some o => ops.push o
  | none => ops

/-- Size after `pushOpt`. -/
theorem size_pushOpt (ops : Array Op) (o : Option Op) :
    (pushOpt ops o).size = ops.size + (if o.isSome then 1 else 0) := by
  cases o <;> simp [pushOpt]

/-- The **reference** tokenizer loop (`step`) from `pos` with pending operands `stk`, output
`ops` and warning count `warn`. -/
def runRef (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (ops : Array Op) (warn : Nat) : TokResult :=
  if hp : pos < bytes.size then
    match step limits bytes pos stk with
    | none => ⟨ops, warn + (if stk.isEmpty then 0 else 1), false⟩
    | some s =>
      if s.emit.isSome && limits.maxOpsPerPage ≤ ops.size then ⟨ops, warn + 1, true⟩
      else
        have := lt_jumpPos bytes.size pos s.next
        have := jumpPos_le s.next hp
        runRef limits bytes (jumpPos bytes.size pos s.next) s.stack (pushOpt ops s.emit)
          (warn + s.warn)
  else ⟨ops, warn + (if stk.isEmpty then 0 else 1), false⟩
termination_by bytes.size - pos

/-- The reference tokenizer: `runRef` from the start. -/
def tokenizeRef (limits : Limits) (bytes : ByteArray) : TokResult := runRef limits bytes 0 [] #[] 0

/-- The tokenizer loop (`stepK`) from `pos` with pending operands `stk`, output `ops`, warning
count `warn` and continuation `k`. -/
def runK (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (ops : Array Op) (warn : Nat) (k : Option Cont) : TokResult :=
  if hp : pos < bytes.size then
    match stepK limits bytes pos stk k with
    | none => ⟨ops, warn + (if stk.isEmpty then 0 else 1), false⟩
    | some (s, k') =>
      if s.emit.isSome && limits.maxOpsPerPage ≤ ops.size then ⟨ops, warn + 1, true⟩
      else
        have := lt_jumpPos bytes.size pos s.next
        have := jumpPos_le s.next hp
        runK limits bytes (jumpPos bytes.size pos s.next) s.stack (pushOpt ops s.emit)
          (warn + s.warn) k'
  else ⟨ops, warn + (if stk.isEmpty then 0 else 1), false⟩
termination_by bytes.size - pos

/-! ### Inline image dictionaries with the literal-end table (task 13.47)

A failed inline image dictionary resumes after the next `EI`; a dictionary that fails on an
unterminated `(` (a key, a value, or inside an array or dictionary value) has scanned to the end
of the input, so `n` of them (`BI ( EI` repeated) cost `n` times the stream. `inlineDictT` reads
the same tokens with `Lex.nextT` and `ObjParse.parseObjTokT`, which answer an unterminated `(`
from a table of literal-string ends built once per stream (`Lex.LitTable.lazy`, shared by every
step of `runKT`, used after the first step with a warning). `inlineDictT_eq` … `runKT_eq`: each is equal to the function it replaces, so
`run` (now `runKT`) is still `runK` and every bound below still holds. -/

/-- `inlineDict` with `Lex.nextT` and `ObjParse.parseObjTokT`. The guard
`pos < r ∧ r ≤ bytes.size` (instead of `pos < r`) always agrees with `inlineDict`'s
(`ObjParse.parseObjTok_pos`); it carries the termination argument, so no lexer equation is
matched on. -/
def inlineDictT (fuel : Nat) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes)) (pos : Nat)
    (acc : Dict) (seen : ObjParse.KeySet) : Option (Dict × Nat) :=
  match Lex.nextT bytes tb pos with
  | .ok (some (.keyword kw, q)) => if kw = kwID then some (acc.reverse, q) else none
  | .ok (some (.name k, q)) =>
    if seen.contains k.bytes then none
    else
      match Lex.nextT bytes tb q with
      | .ok (some (t2, q2)) =>
        match ObjParse.parseObjTokT fuel bytes tb q t2 q2 with
        | .ok (v, r) =>
          if _hr : pos < r ∧ r ≤ bytes.size then
            inlineDictT fuel bytes tb r ((k, v) :: acc) (seen.insert k.bytes)
          else none
        | .error _ => none
      | _ => none
  | _ => none
termination_by bytes.size - pos
decreasing_by omega

/-- **`inlineDictT` is `inlineDict`**, whatever the table. -/
theorem inlineDictT_eq (fuel : Nat) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes))
    (pos : Nat) (acc : Dict) (seen : ObjParse.KeySet) :
    inlineDictT fuel bytes tb pos acc seen = inlineDict fuel bytes pos acc seen := by
  induction h : bytes.size - pos using Nat.strongRecOn generalizing pos acc seen with
  | _ m ih =>
    symm
    rw [inlineDict]
    split
    · rename_i kw q heq
      rw [inlineDictT]
      conv => rhs; rw [Lex.nextT_eq, heq]
    · rename_i k q heq
      rw [inlineDictT]
      conv => rhs; rw [Lex.nextT_eq, heq]
      dsimp only
      split
      · rfl
      · rw [Lex.nextT_eq]
        split
        · rename_i t2 q2 heq2
          have hp2 := Lex.next_pos bytes q t2 q2 heq2
          rw [ObjParse.parseObjTokT_eq]
          split
          · rename_i v r hv
            have hr := ObjParse.parseObjTok_pos fuel bytes q t2 q2 v r hp2.2 hv
            split
            · rename_i hpr
              rw [dite_eq_left ⟨hpr, hr.2⟩]
              exact (ih (bytes.size - r) (by omega) r _ _ rfl).symm
            · rename_i hn
              rw [dite_eq_right (fun hh => hn hh.1)]
          · rfl
        · rfl
    · rename_i hk hn
      rw [inlineDictT, Lex.nextT_eq]
      split
      · rename_i heq; exact absurd heq (hk _ _)
      · rename_i heq; exact absurd heq (hn _ _)
      · rfl

/-- `inlineImage` with `inlineDictT` once `armed` (`inlineDict` before). -/
def inlineImageT (limits : Limits) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes))
    (armed : Bool) (pos q : Nat) (stk : List PdfObject) : StepOut :=
  let off := ObjParse.tokStart bytes pos
  let w0 := if stk.isEmpty then 0 else 1
  match (if armed then inlineDictT limits.maxObjectDepth bytes tb q [] ∅
      else inlineDict limits.maxObjectDepth bytes q [] ∅) with
  | some (d0, r) =>
    let d := expandInline d0
    let start := match bytes[r]? with
      | some b => if Lex.isWhite b then r + 1 else r
      | none => r
    match imageEnd bytes d start with
    | some (dataEnd, after) =>
      ⟨after, [], some ⟨[.dict d], kwBI, off, bytes.extract start dataEnd⟩, w0⟩
    | none =>
      ⟨bytes.size, [], some ⟨[.dict d], kwBI, off, bytes.extract start bytes.size⟩, w0 + 1⟩
  | none =>
    match findEI bytes q with
    | some i => ⟨i + 2, [], none, w0 + 1⟩
    | none => ⟨bytes.size, [], none, w0 + 1⟩

/-- `inlineImageT` is `inlineImage`. -/
theorem inlineImageT_eq (limits : Limits) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes))
    (armed : Bool) (pos q : Nat) (stk : List PdfObject) :
    inlineImageT limits bytes tb armed pos q stk = inlineImage limits bytes pos q stk := by
  simp only [inlineImageT, inlineImage, inlineDictT_eq, ite_self]

/-- `stepTok` with `inlineImageT` for the keyword `BI`. -/
def stepTokT (limits : Limits) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes))
    (armed : Bool) (pos : Nat) (stk : List PdfObject) (t : Token) (q : Nat) : StepOut :=
  if t = .keyword kwBI then inlineImageT limits bytes tb armed pos q stk
  else stepTok limits bytes pos stk t q

/-- `stepTokT` is `stepTok`. -/
theorem stepTokT_eq (limits : Limits) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes))
    (armed : Bool) (pos : Nat) (stk : List PdfObject) (t : Token) (q : Nat) :
    stepTokT limits bytes tb armed pos stk t q = stepTok limits bytes pos stk t q := by
  unfold stepTokT
  split
  · rename_i ht
    subst ht
    rw [inlineImageT_eq]
    simp [stepTok, ObjParse.keywordObj, kwBI, ObjParse.kwTrue, ObjParse.kwFalse,
      ObjParse.kwNull]
  · rfl

/-- `stepK` with `stepTokT`. -/
def stepKT (limits : Limits) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes))
    (armed : Bool) (pos : Nat) (stk : List PdfObject) (k : Option Cont) :
    Option (StepOut × Option Cont) :=
  match Lex.next bytes pos with
  | .error e => some (lexErrStep bytes pos e, k)
  | .ok none => none
  | .ok (some (t, q)) =>
    match t with
    | .arrayOpen | .dictOpen =>
      match operand limits bytes pos t q (t == .dictOpen) k with
      | (.ok (o, r), k') => some (⟨r, o :: stk, none, 0⟩, k')
      | (.error e, k') => some (⟨resumeAfter q e, [], none, 1⟩, k')
    | _ => some (stepTokT limits bytes tb armed pos stk t q, k)

/-- `stepKT` is `stepK`. -/
theorem stepKT_eq (limits : Limits) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes))
    (armed : Bool) (pos : Nat) (stk : List PdfObject) (k : Option Cont) :
    stepKT limits bytes tb armed pos stk k = stepK limits bytes pos stk k := by
  simp only [stepKT, stepK, stepTokT_eq]

/-- `runK` with `stepKT`: the loop `run` runs. It arms the table (`armed`) after the first step
with a warning (a failed inline image dictionary is one), so a stream without one never builds
it. -/
def runKT (limits : Limits) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes)) (armed : Bool)
    (pos : Nat) (stk : List PdfObject) (ops : Array Op) (warn : Nat) (k : Option Cont) :
    TokResult :=
  if hp : pos < bytes.size then
    match stepKT limits bytes tb armed pos stk k with
    | none => ⟨ops, warn + (if stk.isEmpty then 0 else 1), false⟩
    | some (s, k') =>
      if s.emit.isSome && limits.maxOpsPerPage ≤ ops.size then ⟨ops, warn + 1, true⟩
      else
        have := lt_jumpPos bytes.size pos s.next
        have := jumpPos_le s.next hp
        runKT limits bytes tb (armed || s.warn != 0) (jumpPos bytes.size pos s.next) s.stack
          (pushOpt ops s.emit) (warn + s.warn) k'
  else ⟨ops, warn + (if stk.isEmpty then 0 else 1), false⟩
termination_by bytes.size - pos

/-- **`runKT` is `runK`**, whatever the table. -/
theorem runKT_eq (limits : Limits) (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes))
    (armed : Bool) (pos : Nat) (stk : List PdfObject) (ops : Array Op) (warn : Nat)
    (k : Option Cont) :
    runKT limits bytes tb armed pos stk ops warn k = runK limits bytes pos stk ops warn k := by
  fun_induction runK limits bytes pos stk ops warn k generalizing armed with
  | case1 pos stk ops warn k hp hs =>
    rw [runKT, dite_eq_left hp, stepKT_eq, hs]
  | case2 pos stk ops warn k hp s k' hs hc =>
    rw [runKT, dite_eq_left hp, stepKT_eq, hs]
    simp only [hc, ite_true]
  | case3 pos stk ops warn k hp s k' hs hc _ _ ih =>
    rw [runKT, dite_eq_left hp, stepKT_eq, hs]
    simp only [hc, Bool.false_eq_true, ite_false]
    exact ih _
  | case4 pos stk ops warn k hp =>
    rw [runKT, dite_eq_right hp]

/-- The tokenizer loop from `pos` with pending operands `stk`, output `ops` and warning count
`warn` (no continuation yet). -/
def run (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (ops : Array Op) (warn : Nat) : TokResult :=
  runKT limits bytes (Lex.LitTable.lazy bytes) false pos stk ops warn none

/-- `run` is `runK` without a continuation (task 13.47: `runKT_eq`). -/
theorem run_eq_runK (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (ops : Array Op) (warn : Nat) : run limits bytes pos stk ops warn = runK limits bytes pos stk ops warn none :=
  runKT_eq limits bytes _ false pos stk ops warn none

/-- **Entry point.** Tokenize a whole content stream. Total; never fails. -/
def tokenize (limits : Limits) (bytes : ByteArray) : TokResult := run limits bytes 0 [] #[] 0

/-- Each step emits at most one operator per byte consumed (`runK`). -/
theorem runK_ops_le (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (ops : Array Op) (warn : Nat) (k : Option Cont) :
    (runK limits bytes pos stk ops warn k).ops.size ≤ ops.size + (bytes.size - pos) := by
  fun_induction runK limits bytes pos stk ops warn k with
  | case1 => simp
  | case2 => simp
  | case3 pos stk ops warn k hp s k' _ _ ih =>
    have h1 := lt_jumpPos bytes.size pos s.next
    have h2 := jumpPos_le s.next hp
    have h3 := size_pushOpt ops s.emit
    split at h3 <;> omega
  | case4 => simp

/-- Each step emits at most one operator per byte consumed. -/
theorem run_ops_le (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (ops : Array Op) (warn : Nat) :
    (run limits bytes pos stk ops warn).ops.size ≤ ops.size + (bytes.size - pos) :=
  run_eq_runK limits bytes pos stk ops warn ▸ runK_ops_le limits bytes pos stk ops warn none

/-- The loop never pushes past `Limits.maxOpsPerPage` (`runK`). -/
theorem runK_ops_le_max (limits : Limits) (bytes : ByteArray) (pos : Nat)
    (stk : List PdfObject) (ops : Array Op) (warn : Nat) (k : Option Cont)
    (h : ops.size ≤ limits.maxOpsPerPage) :
    (runK limits bytes pos stk ops warn k).ops.size ≤ limits.maxOpsPerPage := by
  fun_induction runK limits bytes pos stk ops warn k with
  | case1 => exact h
  | case2 => exact h
  | case3 pos stk ops warn k hp s k' _ hc _ _ ih =>
    apply ih
    rw [size_pushOpt]
    cases he : s.emit.isSome
    · simp; exact h
    · simp only [he, Bool.true_and, decide_eq_true_eq, Nat.not_le] at hc
      simp; omega
  | case4 => exact h

/-- The loop never pushes past `Limits.maxOpsPerPage`. -/
theorem run_ops_le_max (limits : Limits) (bytes : ByteArray) (pos : Nat)
    (stk : List PdfObject) (ops : Array Op) (warn : Nat) (h : ops.size ≤ limits.maxOpsPerPage) :
    (run limits bytes pos stk ops warn).ops.size ≤ limits.maxOpsPerPage :=
  run_eq_runK limits bytes pos stk ops warn ▸ runK_ops_le_max limits bytes pos stk ops warn none h

/-- **Bound.** A content stream of `n` bytes yields at most `n` operators. -/
theorem tokenize_ops_le (limits : Limits) (bytes : ByteArray) :
    (tokenize limits bytes).ops.size ≤ bytes.size := by
  have := run_ops_le limits bytes 0 [] #[] 0
  simp only [List.size_toArray, List.length_nil, Nat.sub_zero, Nat.zero_add] at this
  exact this

/-- **Bound.** At most `Limits.maxOpsPerPage` operators. -/
theorem tokenize_ops_le_max (limits : Limits) (bytes : ByteArray) :
    (tokenize limits bytes).ops.size ≤ limits.maxOpsPerPage :=
  run_ops_le_max limits bytes 0 [] #[] 0 (Nat.zero_le _)

end Ops

/-! ## Samples -/

section Tests

private def opStr (o : Op) : String := String.ofList (o.op.map (fun b => Char.ofNat b.toNat))

private def tk (s : String) : TokResult := Ops.tokenize {} s.toUTF8

private def names (s : String) : List String := (tk s).ops.toList.map opStr

private def nOperands (s : String) : List Nat := (tk s).ops.toList.map (·.operands.length)

#guard names "0 0 10 20 re f" == ["re", "f"]
#guard nOperands "0 0 10 20 re f" == [4, 0]
#guard names "[(A) -250 (B)] TJ /F1 12 Tf true false null x" == ["TJ", "Tf", "x"]
#guard nOperands "[(A) -250 (B)] TJ /F1 12 Tf true false null x" == [1, 2, 3]
#guard (tk "q 1 0 0 1 0 0 cm Q").warnings == 0
-- inline image: 4 binary bytes, including a fake ` EI` inside data is avoided by `/L`
#guard names "BI /W 2 /H 2 /CS /G /BPC 8 ID \x01\x02\x03\x04 EI Q" == ["BI", "Q"]
#guard ((tk "BI /W 2 /H 2 /CS /G /BPC 8 ID \x01\x02\x03\x04 EI Q").ops[0]?.map
    (·.data.toList)) == some [1, 2, 3, 4]
#guard ((tk "BI /W 2 /H 2 /CS /G /BPC 8 ID \x01\x02\x03\x04 EI Q").ops[0]?.map
    (·.operands.length)) == some 1
#guard ((tk "BI /L 7 ID ab EI c\nEI Q").ops[0]?.map (·.data.size)) == some 7
#guard names "BI /L 7 ID ab EI c\nEI Q" == ["BI", "Q"]
#guard (tk "BI /W 1 ID ab").warnings == 1           -- no EI: data to end
#guard names "BI 5 ID xx EI Q" == ["Q"]              -- malformed dict: skipped
-- lexer garbage mid-stream recovers
#guard names "1 0 0 RG ) 5 w /a#zz x 2 w" == ["RG", "w", "x", "w"]
#guard nOperands "1 0 0 RG ) 5 w /a#zz x 2 w" == [3, 1, 0, 1]
#guard (tk "1 0 0 RG ) 5 w /a#zz x 2 w").warnings == 2
#guard names "1 2 (unterminated" == []
-- unterminated array before an operator: resume at the operator
#guard names "[(A) 1 TJ 0 g" == ["TJ", "g"]
#guard names "] 1 w" == ["w"]
#guard (tk "1 2").warnings == 1
-- abbreviations expanded; the unfiltered length skips an ` EI ` inside the samples
private def bi1 : String := "BI /W 4 /H 1 /CS /G /BPC 8 /F /AHx ID 00ff> EI Q"
#guard ((tk bi1).ops[0]?.map (·.operands)) == some [.dict
  [(Name.ofString "Width", .int 4), (Name.ofString "Height", .int 1),
   (Name.ofString "ColorSpace", .name (Name.ofString "DeviceGray")),
   (Name.ofString "BitsPerComponent", .int 8),
   (Name.ofString "Filter", .name (Name.ofString "ASCIIHexDecode"))]]
#guard ((tk "BI /W 4 /H 1 /CS /G /BPC 8 ID a EI EI Q").ops[0]?.map (·.data.size)) == some 4
#guard names "BI /W 4 /H 1 /CS /G /BPC 8 ID a EI EI Q" == ["BI", "Q"]
#guard ((tk "BI /W 4 /H 1 /CS /G /BPC 8 ID a EI EI Q").ops[0]?.map (·.data.toList)) ==
  some [97, 32, 69, 73]
#guard ((tk "BI /IM true /W 9 /H 2 ID abcd EI").ops[0]?.map (·.data.size)) == some 4
#guard (Ops.expandInline [(Name.ofString "CS", .array [.name (Name.ofString "I"),
    .name (Name.ofString "RGB"), .int 1, .string [0, 0, 0, 255, 255, 255].toByteArray])]) ==
  [(Name.ofString "ColorSpace", .array [.name (Name.ofString "Indexed"),
    .name (Name.ofString "DeviceRGB"), .int 1, .string [0, 0, 0, 255, 255, 255].toByteArray])]
#guard (Ops.tokenize { maxOpsPerPage := 2 } "q q q".toUTF8).truncated
#guard (Ops.tokenize { maxOpsPerPage := 2 } "q q q".toUTF8).ops.size == 2

-- task 13.29: the resumable operand parse agrees with the reference tokenizer
private def sameTok (a b : TokResult) : Bool :=
  a.warnings == b.warnings && a.truncated == b.truncated && a.ops.size == b.ops.size &&
  (a.ops.toList.zip b.ops.toList).all (fun (x, y) =>
    x.operands == y.operands && x.op == y.op && x.offset == y.offset &&
    x.data.toList == y.data.toList)

private def agree (lim : Limits) (s : String) : Bool :=
  sameTok (Ops.tokenize lim s.toUTF8) (Ops.tokenizeRef lim s.toUTF8)

private def deepSamples : List String :=
  ["[ [ [ [ [ 1 2 ] ] x", "[ [ [ [ [ [ ] ] ] ] ] ] ] TJ",
   "<< /a << /b << /c [ 1 ] >> >> >> y", "<< /a [ << /b [ << /c 1 >> ] >> ] >> d",
   "[ 1 0 R [ 2 0 R [ (s) [ /n [ ] ] ] ] ] TJ 1 0 R [ [ [ [ x",
   "[ [ [ [ } ] ] ] q", "<< /a << /a [ [ [ 1 >> >> Q",
   "<< /a 1 /b << /a 2 /c [ [ [ ] ] ] >> /a 3 >> x",
   "[ [ [ [ ] [ [ ] [ [ ] [ [ ] [ [ ] ] ] ] ] ] ] ] w",
   "[ 1 [ 2 [ 3 [ 4 [ 5 [ 6 ] ] ] ] ] ] Tj [ [ [ BI /W 1 ID a EI [ [ ",
   "<< /k [ << /k [ << /k [ << /k 1 >> ] >> ] >> ] /k 2 >> gs <<"]

-- task 13.47: inline image dictionaries with unterminated (and nested) literal strings
private def litSamples : List String :=
  ["BI ( EI\nBI ( EI\n Q", "BI /K ( EI\nBI /K [ ( EI\nBI /K << /a ( >> EI Q",
   "BI /W 1 /H 1 /CS [/I /RGB 0 (abc)] /BPC 8 ID x EI Q ((x) (", "BI /K ((a) EI Q (",
   "BI /K (a\\) EI\n(b) Tj BI /K ( EI Q"]
#guard litSamples.all (agree {})
#guard names "BI ( EI\nBI /K [ ( EI\n2 w" == ["w"]
#guard [1, 2, 3, 4].all fun d => deepSamples.all (agree { maxObjectDepth := d })
#guard [1, 2, 3].all fun d =>
  deepSamples.all (agree { maxObjectDepth := d, maxOpsPerPage := 2 })
-- a run of unclosed brackets at the default depth: one warning per bracket but the last
-- `maxObjectDepth - 1`, as the reference
#guard agree {} (String.join (List.replicate 600 "[ "))
#guard (Ops.tokenize {} (String.join (List.replicate 600 "[ ")).toUTF8).warnings == 600 - 255
#guard agree {} (String.join (List.replicate 400 "<< /a ") ++ "1 >> x")
#guard agree {} (String.join (List.replicate 300 "[ 1 /a (s) ") ++ "] ] ] Tj")

end Tests

end SafePdf.Core.Content
