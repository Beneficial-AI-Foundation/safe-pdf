import SafePdf.Core.Doc
import SafePdf.Core.Print

/-!
# Signature fields, `/ByteRange` well-formedness and signature coverage (task 14.7)

Plan.md §6 Phase 14 ("ByteRange + the coverage theorem (the payoff)"), §4 S6 (unambiguous
interpretation across incremental updates); ISO 32000-2 §12.7.5.5 (signature fields),
§12.8.1 (signature dictionaries, `/ByteRange`, `/Contents`), §7.5.6 (incremental updates).

Pure structure, no cryptography: what a signature's `/ByteRange` covers, and what the
displayed document shows that the signed revision did not. The digest and the CMS check are
tasks 14.6/14.8; this module answers *which bytes and which revision* a signature is about.

* **Harvesting** (`harvest`): the catalog's `/AcroForm /Fields`, walked through `/Kids` with
  the inheritable `/FT` and `/V` (§12.7.4.1), bounded by `Limits.maxSigNodes` nodes and
  `Limits.maxSigFieldDepth` levels; every node whose field type is `/Sig` and whose value is not
  `null` contributes its `/V` (deduplicated: a parent and its widget kids share one value).
* **Locating `/Contents`** (`locateContents`): the signature dictionary must be an indirect
  object stored uncompressed (`n g obj << … >>` at the offset of its xref entry); a token walk
  over its top-level keys finds the byte span `[p, q)` of the `/Contents` value, which must
  be one hexadecimal string token (delimiters included).
* **`/ByteRange` well-formedness** (`checkRange`, decidable): exactly four integers
  `[0 a b c]`, none negative, the first `0`; `a ≤ b` (else the ranges overlap); `b + c` at
  most the file length; and the gap `[a, b)` is exactly the `/Contents` token span. Then the
  covered bytes are `bytes[0, a) ++ bytes[b, b + c)` (`covered`) and the covered *prefix* is
  `bytes[0, b + c)`: the file up to the end of the second range, hole included.
* **The revision rule** (`coverageOf`): the covered prefix must end exactly at the end of a
  revision, namely with `%%EOF` followed by at most one end-of-line (`endsAtEof`: nothing, CR,
  LF or CR LF), it must open on the strict path by itself (`Open.strictOpen`), and its
  cross-reference chain must be the oldest part of the whole file's chain
  (`isTail revs revsP`: the file's chain is `newer ++ revsP`, compared field by field, so the
  prefix's revisions are the file's revisions 0..i, oldest first). A prefix ending mid-revision
  fails one of the three.
* **Coverage** (`sigCoverage`): the object-level differences between the signed document
  (the strict open of the prefix) and the displayed one (the strict open of the whole file):
  for every object number in either cross-reference section, its value (`objValue`: absent,
  broken, or present with generation and body, fetched by `OpenDoc.getObject`) in both
  documents; a difference is reported as `added`, `freed` or `changed`. Values are compared,
  not xref entries, so an unchanged entry whose indirect `/Length` or object stream changed
  is reported too.

* **Trailer changes** (task 14.19, `trailerChanges`): the trailer entries that select what
  is displayed or how it is read, compared between the two documents' newest trailers and
  reported as `trailer /Root: 1 0 R → 11 0 R`. **Reported:** `/Root` (the catalog: which
  document is shown — a swap to a second document already present in the signed revision
  changes no object value), `/Encrypt` (whether and how the file is decrypted) and `/Info`
  (the document information shown as properties). **Not reported, by decision:** `/ID` (its
  second element is meant to change with every update, ISO 32000-2 §14.4; its only effect on
  reading, the file key of an encrypted file, already shows in the object values, which are
  compared after decryption), `/Size`, `/Prev`, `/XRefStm` (structure, checked by the strict
  open and the chain rule).
* **Bytes after the covered prefix** (task 14.20, `trailingBytes`): the number of bytes from
  the covered end to the end of the file, `0` when they are all PDF whitespace. When the
  signature covers every displayed revision, such bytes belong to no displayed revision (an
  update whose final `startxref` points back at the signed revision is skipped by this reader
  but shown by object-scanning ones), and the verdict never says "covers the whole document".

The theorems (`Spec/SigCoverage.lean`): the check is equivalent to its specification, the
covered prefix parses strictly as revisions 0..i of the file's chain, and `sigCoverage`
enumerates exactly the objects whose value differs (the anti-shadow-attack property); no
trailer change means the same catalog, and with no listed object reachable from it, the same
object graph (`Spec.SigCoverage.reach_iff`).

**Memory** (task 14.20): the covered prefix is opened as its own `ByteArray`. When the
signature covers the whole file (`e = size`, the usual single signature) that is the input
itself, shared, not a copy (`prefixOf`); otherwise it is one copy of `e` bytes, alive while the
signed document is compared. A window of the input instead of the copy would need an end bound
threaded through the lexer, the object and cross-reference parsers and `OpenDoc` (every one
reads to `bytes.size`), with the read-window lemmas of `Spec.PrefixStableRev` restated for it —
a refactor of the parsing layer, not done here.

Bounds: `Limits.maxSigNodes` field nodes, `Limits.maxSigFieldDepth` levels, the `/Contents`
walk has the file size as fuel. Each checked signature strict-opens its prefix once and
fetches every object of both documents once (`OpenDoc.getObject`, itself bounded by
`Limits`).
-/

namespace SafePdf.Core.Sig.Coverage

open SafePdf SafePdf.Core
open SafePdf.Core.Open (OpenDoc)
open SafePdf.Core.Xref (XrefEntry XrefSection Trailer)
open SafePdf.Core.Xref.Chain (Revision)

/-! ## Signature fields -/

/-- `/FT`. -/
def nameFT : Name := Name.ofString "FT"
/-- `/V`. -/
def nameV : Name := Name.ofString "V"
/-- `/T`. -/
def nameT : Name := Name.ofString "T"
/-- `/Sig`. -/
def nameSig : Name := Name.ofString "Sig"
/-- `/Contents`. -/
def nameContents : Name := Name.ofString "Contents"
/-- `/ByteRange`. -/
def nameByteRange : Name := Name.ofString "ByteRange"

/-- A harvested signature field: its (partial) name and its raw `/V` value (an indirect
reference to the signature dictionary, for a well-formed field). -/
structure SigField where
  /-- The nearest `/T` (partial field name), if any. -/
  name : Option ByteArray
  /-- The raw `/V` value, unresolved. -/
  value : PdfObject

/-- A field-tree node waiting to be visited, with the inherited `/FT`, `/V` and `/T`. -/
structure Node where
  /-- The node (usually an indirect reference). -/
  obj : PdfObject
  /-- Inherited field type. -/
  ft : Option Name
  /-- Inherited value. -/
  v : Option PdfObject
  /-- Inherited partial name. -/
  t : Option ByteArray
  /-- Depth below `/Fields`. -/
  depth : Nat

/-- Visit field nodes depth first (at most `fuel` of them), collecting the distinct `/V`
values of `/Sig` fields in order of first appearance. -/
def harvestGo (d : OpenDoc) (limits : Limits) : Nat → List Node → List SigField → List SigField
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, nd :: rest, acc =>
    match Doc.resolve d limits nd.obj with
    | .ok (.dict fd) =>
      let ft := match Dict.get? fd nameFT with
        | some (.name n) => some n
        | _ => nd.ft
      let v := (Dict.get? fd nameV).or nd.v
      let t := match Dict.get? fd nameT with
        | some (.string s) => some s
        | _ => nd.t
      let acc' := match ft, v with
        | some f, some vv =>
          if f = nameSig ∧ vv ≠ .null ∧ ¬ acc.any (fun s => decide (s.value = vv)) then
            ⟨t, vv⟩ :: acc
          else acc
        | _, _ => acc
      let kids := if nd.depth < limits.maxSigFieldDepth then
          match Doc.key d limits fd "Kids" with
          | .ok (.array ks) => ks.take limits.maxSigNodes
          | _ => []
        else []
      harvestGo d limits fuel (kids.map (fun k => ⟨k, ft, v, t, nd.depth + 1⟩) ++ rest) acc'
    | _ => harvestGo d limits fuel rest acc

/-- **The signature fields of a document** (ISO 32000-2 §12.7.5.5): catalog `/AcroForm
/Fields`, walked through `/Kids` with inheritance, bounded. -/
def harvest (d : OpenDoc) (limits : Limits) : List SigField :=
  match d.trailer.root? with
  | none => []
  | some (n, g) =>
    match Doc.resolve d limits (.ref n g) with
    | .ok (.dict cat) =>
      match Doc.key d limits cat "AcroForm" with
      | .ok (.dict af) =>
        match Doc.key d limits af "Fields" with
        | .ok (.array fs) =>
          harvestGo d limits limits.maxSigNodes
            ((fs.take limits.maxSigNodes).map (fun f => ⟨f, none, none, none, 0⟩)) []
        | _ => []
      | _ => []
    | _ => []

/-! ## Locating the `/Contents` token -/

/-- Skip the rest of a container whose opening token was read: `depth` containers are open.
Returns the position after the closing token. -/
def skipNested (bytes : ByteArray) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, pos, depth =>
    match Lex.next bytes pos with
    | .ok (some (t, q)) =>
      match t with
      | .arrayOpen | .dictOpen => skipNested bytes fuel q (depth + 1)
      | .arrayClose | .dictClose => if depth ≤ 1 then some q else skipNested bytes fuel q (depth - 1)
      | _ => skipNested bytes fuel q depth
    | _ => none

/-- Where the top-level key walk of a dictionary stands. -/
inductive WalkState where
  /-- Expecting a key (or `>>`). -/
  | key
  /-- Expecting the value of key `k`. -/
  | value (k : Name)
  /-- After an integer value: either a key follows or the `g R` of a reference. -/
  | afterInt
  /-- After two integers: expecting `R`. -/
  | afterInt2

/-- Walk the top-level entries of a dictionary (after its `<<`) until the value of
`/Contents`: its span `[p, q)` if it is one hexadecimal string token, else `none` (also when
`/Contents` is absent, the dictionary is malformed, or `fuel` runs out). -/
def findContents (bytes : ByteArray) : Nat → Nat → WalkState → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, pos, st =>
    let p := Lex.skipWs bytes pos false
    match Lex.tokenAt bytes p with
    | .ok (some (t, q)) =>
      match st, t with
      | .key, .name k => findContents bytes fuel q (.value k)
      | .key, _ => none
      | .value k, t =>
        if k = nameContents then
          match t with
          | .hexString _ => some (p, q)
          | _ => none
        else
          match t with
          | .arrayOpen | .dictOpen =>
            match skipNested bytes fuel q 1 with
            | some q' => findContents bytes fuel q' .key
            | none => none
          | .int _ => findContents bytes fuel q .afterInt
          | _ => findContents bytes fuel q .key
      | .afterInt, .int _ => findContents bytes fuel q .afterInt2
      | .afterInt, .name k => findContents bytes fuel q (.value k)
      | .afterInt, _ => none
      | .afterInt2, .keyword kw => if kw = ObjParse.kwR then findContents bytes fuel q .key else none
      | .afterInt2, _ => none
    | _ => none

/-- **The `/Contents` span of signature dictionary `n g R`** in document `d`: the object must
be in use (not in an object stream) at offset `off`, start with the header `n g obj` and
`<<`, and its top-level `/Contents` value must be one hexadecimal string token. -/
def locateContents (d : OpenDoc) (n g : Nat) : Option (Nat × Nat) :=
  match d.lookup n with
  | some (.inUse off g') =>
    if g' = g then
      match ObjParse.parseHeader d.bytes off with
      | .ok (n', g'', q) =>
        if n' = n ∧ g'' = g then
          match Lex.next d.bytes q with
          | .ok (some (.dictOpen, q')) => findContents d.bytes d.bytes.size q' .key
          | _ => none
        else none
      | .error _ => none
    else none
  | _ => none

/-! ## `/ByteRange` well-formedness -/

/-- Why a signature's coverage could not be established. -/
inductive Flaw where
  /-- `/V` is not an indirect reference (its bytes cannot be located). -/
  | notIndirect
  /-- `/V` does not resolve to a dictionary. -/
  | notSigDict
  /-- The signature dictionary has no `/ByteRange`. -/
  | byteRangeMissing
  /-- `/ByteRange` is not an array of exactly four integers. -/
  | byteRangeShape
  /-- A `/ByteRange` entry is negative. -/
  | byteRangeNegative
  /-- The first range does not start at byte 0. -/
  | byteRangeStart
  /-- The second range starts before the end of the first (`b < a`). -/
  | overlap
  /-- `b + c` is past the end of the file. -/
  | pastEof
  /-- The `/Contents` hexadecimal string of the signature dictionary could not be located
  (object stream, header mismatch, not a hex string). -/
  | contentsUnlocatable
  /-- The gap `[a, b)` is not exactly the `/Contents` token. -/
  | gapNotContents
  /-- The covered prefix does not end with `%%EOF` and at most one end-of-line. -/
  | notRevisionEnd
  /-- The covered prefix does not open on the strict path. -/
  | prefixNotStrict (e : Error)
  /-- The covered prefix's cross-reference chain is not the oldest part of the file's chain. -/
  | chainMismatch
  deriving Repr

/-- A short tag naming the flaw (for tests and verdicts). -/
def Flaw.tag : Flaw → String
  | .notIndirect => "not-indirect"
  | .notSigDict => "not-sig-dict"
  | .byteRangeMissing => "byterange-missing"
  | .byteRangeShape => "byterange-shape"
  | .byteRangeNegative => "byterange-negative"
  | .byteRangeStart => "byterange-start"
  | .overlap => "overlap"
  | .pastEof => "past-eof"
  | .contentsUnlocatable => "contents-unlocatable"
  | .gapNotContents => "gap-not-contents"
  | .notRevisionEnd => "not-revision-end"
  | .prefixNotStrict _ => "prefix-not-strict"
  | .chainMismatch => "chain-mismatch"

/-- The three numbers `a b c` of a `/ByteRange [0 a b c]`: exactly four integers, none
negative, the first `0`. -/
def parseRange : PdfObject → Except Flaw (Nat × Nat × Nat)
  | .array [.int s, .int a, .int b, .int c] =>
    if s < 0 ∨ a < 0 ∨ b < 0 ∨ c < 0 then .error .byteRangeNegative
    else if s ≠ 0 then .error .byteRangeStart
    else .ok (a.toNat, b.toNat, c.toNat)
  | _ => .error .byteRangeShape

/-- **`/ByteRange` well-formedness** (decidable): `parseRange`, then `a ≤ b` (no overlap),
`b + c ≤ size`, and the gap `[a, b)` is exactly the located `/Contents` token span
(nonempty). Returns `(a, b, c)`. -/
def checkRange (size : Nat) (span : Option (Nat × Nat)) (br : PdfObject) :
    Except Flaw (Nat × Nat × Nat) :=
  match parseRange br with
  | .error f => .error f
  | .ok (a, b, c) =>
    if b < a then .error .overlap
    else if size < b + c then .error .pastEof
    else
      match span with
      | none => .error .contentsUnlocatable
      | some (p, q) => if p = a ∧ q = b ∧ a < b then .ok (a, b, c) else .error .gapNotContents

/-- The bytes a well-formed `/ByteRange [0 a b c]` covers: `bytes[0, a) ++ bytes[b, b + c)`
(what the signature digest is computed over). -/
def covered (bytes : ByteArray) (a b c : Nat) : ByteArray :=
  bytes.extract 0 a ++ bytes.extract b (b + c)

/-! ## The revision rule -/

/-- **The revision-end rule**: the input ends with `%%EOF` followed by at most one
end-of-line (nothing, CR, LF, or CR LF). -/
def endsAtEof (p : ByteArray) : Bool :=
  let n := p.size
  (decide (5 ≤ n) && Xref.matchAt p (n - 5) Xref.kwEOF) ||
  (decide (6 ≤ n) && Xref.matchAt p (n - 6) Xref.kwEOF &&
    (p[n - 1]? == some 10 || p[n - 1]? == some 13)) ||
  (decide (7 ≤ n) && Xref.matchAt p (n - 7) Xref.kwEOF && p[n - 2]? == some 13 &&
    p[n - 1]? == some 10)

/-- Field-by-field equality of trailers. -/
def trailerEq (t t' : Trailer) : Bool :=
  decide (t.dict = t'.dict) && decide (t.size = t'.size) && decide (t.prev? = t'.prev?) &&
    decide (t.root? = t'.root?) && decide (t.xrefStm? = t'.xrefStm?) &&
    decide (t.encrypted = t'.encrypted)

/-- Field-by-field equality of revisions (section entries, trailer, offset). -/
def revEq (r r' : Revision) : Bool :=
  decide (r.1.entries = r'.1.entries) && trailerEq r.2.1 r'.2.1 && decide (r.2.2 = r'.2.2)

/-- Pointwise `revEq` of two chains. -/
def chainEq : List Revision → List Revision → Bool
  | [], [] => true
  | r :: rs, r' :: rs' => revEq r r' && chainEq rs rs'
  | _, _ => false

/-- **`revsP` is the oldest part of `revs`**: nonempty, no longer, and equal to the last
`revsP.length` revisions of `revs` (chains are newest first). -/
def isTail (revs revsP : List Revision) : Bool :=
  !revsP.isEmpty && decide (revsP.length ≤ revs.length) &&
    chainEq (revs.drop (revs.length - revsP.length)) revsP

/-! ## Object values and differences -/

/-- The value of an object number in a document: absent (free or not listed), broken (the
fetch with the entry's generation fails), or present with the generation and body `getObject` returns for it. -/
inductive ObjVal where
  /-- Free or not listed. -/
  | absent
  /-- Listed with generation `gen`, but fetching it fails. -/
  | broken (gen : Nat)
  /-- Listed with generation `gen`; `getObject` returns `body`. -/
  | present (gen : Nat) (body : IndirectBody)
  deriving DecidableEq

/-- The value of object number `n` in `d` (rule G1 lookup, then `getObject` with the entry's
generation, `0` for an object-stream member). -/
def objValue (d : OpenDoc) (limits : Limits) (n : Nat) : ObjVal :=
  match d.lookup n with
  | some (.inUse _ g) =>
    match d.getObject limits n g with
    | .ok b => .present g b
    | .error _ => .broken g
  | some (.compressed _ _) =>
    match d.getObject limits n 0 with
    | .ok b => .present 0 b
    | .error _ => .broken 0
  | _ => .absent

/-- How an object differs between the signed and the displayed document. -/
inductive ChangeKind where
  /-- Absent when signed, listed now. -/
  | added
  /-- Different value (including broken in one of them). -/
  | changed
  /-- Listed when signed, absent now. -/
  | freed
  deriving DecidableEq, Repr

/-- The difference between the displayed value `now` and the signed value `signed`. -/
def classify (now signed : ObjVal) : Option ChangeKind :=
  if now = signed then none
  else
    match signed, now with
    | .absent, _ => some .added
    | _, .absent => some .freed
    | _, _ => some .changed

/-- The object numbers of either document, ascending and without repetition: the keys of
the merge of both cross-reference sections. -/
def domain (d dP : OpenDoc) : List Nat :=
  (Xref.Chain.mergeTwo d.xref.entries dP.xref.entries).map Prod.fst

/-- **Signature coverage**: the objects of the displayed document `d` whose value differs
from the signed document `dP` (added, changed or freed after signing), ascending by object
number. -/
def sigCoverage (limits : Limits) (d dP : OpenDoc) : List (Nat × ChangeKind) :=
  (domain d dP).filterMap fun n =>
    (classify (objValue d limits n) (objValue dP limits n)).map fun k => (n, k)

/-- The covered prefix `bytes[0, e)` as a `ByteArray`: the input itself when `e` is its size
(no copy: the usual single signature covering the whole file), else the copy `extract`
(equal to `bytes.extract 0 e` in both cases, `Spec.SigCoverage.prefixOf_eq`). -/
def prefixOf (bytes : ByteArray) (e : Nat) : ByteArray :=
  if e = bytes.size then bytes else bytes.extract 0 e

/-- **The signed document of a prefix**: the covered prefix `bytes[0, e)` ends at a revision
end (`endsAtEof`), opens strictly as `dP`, and its chain is the oldest part of the file's chain
`revs`. Returns the number of covered sections and `dP`. -/
def coverageDoc (limits : Limits) (bytes : ByteArray) (revs : List Revision) (e : Nat) :
    Except Flaw (Nat × OpenDoc) :=
  if bytes.size < e then .error .pastEof
  else
    let pre := prefixOf bytes e
    if !endsAtEof pre then .error .notRevisionEnd
    else
      match Xref.Chain.loadChain limits pre with
      | .error err => .error (.prefixNotStrict err)
      | .ok revsP =>
        match Open.strictOpen limits pre with
        | .error err => .error (.prefixNotStrict err)
        | .ok dP =>
          if isTail revs revsP then .ok (revsP.length, dP)
          else .error .chainMismatch

/-- **The coverage of a prefix**: `coverageDoc` (the covered prefix `bytes[0, e)` ends at a
revision end, opens strictly, and its chain is the oldest part of the file's chain `revs`),
then `sigCoverage` of the displayed `d` against the signed document. Returns the number of
covered sections and the object changes. -/
def coverageOf (limits : Limits) (bytes : ByteArray) (revs : List Revision) (d : OpenDoc)
    (e : Nat) : Except Flaw (Nat × List (Nat × ChangeKind)) :=
  match coverageDoc limits bytes revs e with
  | .error fl => .error fl
  | .ok (k, dP) => .ok (k, sigCoverage limits d dP)

/-! ## Trailer changes (task 14.19) -/

/-- The trailer entries compared between the signed and the displayed document. -/
inductive TrailerKey where
  /-- `/Root`: the catalog, i.e. which document is displayed. -/
  | root
  /-- `/Encrypt`: whether and how the file is decrypted. -/
  | encrypt
  /-- `/Info`: the document information dictionary. -/
  | info
  deriving DecidableEq, Repr

/-- The key as written in PDF (`/Root`, `/Encrypt`, `/Info`). -/
def TrailerKey.text : TrailerKey → String
  | .root => "/Root"
  | .encrypt => "/Encrypt"
  | .info => "/Info"

/-- `/Info`. -/
def nameInfo : Name := Name.ofString "Info"

/-- The value of a compared key in a trailer: `/Root` as the reference the strict open uses
(`Trailer.root?`), `/Encrypt` and `/Info` as the raw entries of the trailer dictionary
(`none`: absent). -/
def trailerValue (t : Trailer) : TrailerKey → Option PdfObject
  | .root => t.root?.map fun (n, g) => .ref n g
  | .encrypt => Dict.get? t.dict Xref.nameEncrypt
  | .info => Dict.get? t.dict nameInfo

/-- A compared trailer entry whose value differs between the signed and the displayed
document. -/
structure TrailerChange where
  /-- The entry. -/
  key : TrailerKey
  /-- Its value in the signed document's trailer (`none`: absent). -/
  signed : Option PdfObject
  /-- Its value in the displayed document's trailer (`none`: absent). -/
  now : Option PdfObject
  deriving DecidableEq

/-- The compared keys, in report order. -/
def trailerKeys : List TrailerKey := [.root, .encrypt, .info]

/-- **Trailer changes**: the compared entries (`/Root`, `/Encrypt`, `/Info`) whose value
differs between the newest trailer of the displayed document `d` and that of the signed
document `dP`, in the order of `trailerKeys`. -/
def trailerChanges (d dP : OpenDoc) : List TrailerChange :=
  trailerKeys.filterMap fun k =>
    if trailerValue d.trailer k = trailerValue dP.trailer k then none
    else some ⟨k, trailerValue dP.trailer k, trailerValue d.trailer k⟩

/-- A PDF value as text (its PDF spelling; `absent` when missing). -/
def valueText : Option PdfObject → String
  | none => "absent"
  | some o => String.ofList ((Print.printObj o).map fun b => Char.ofNat b.toNat)

/-- `trailer /Root: 1 0 R → 11 0 R`. -/
def TrailerChange.text (c : TrailerChange) : String :=
  s!"trailer {c.key.text}: {valueText c.signed} → {valueText c.now}"

/-! ## Bytes after the covered prefix (task 14.20) -/

/-- Whether every byte of `bytes` from position `i` on is PDF whitespace (`Lex.isWhite`). -/
def allWhiteFrom (bytes : ByteArray) (i : Nat) : Bool :=
  if h : i < bytes.size then
    if Lex.isWhite bytes[i] then allWhiteFrom bytes (i + 1) else false
  else true
termination_by bytes.size - i

/-- **Bytes after the covered prefix**: `size - e` when a byte at or after `e` is not
whitespace, else `0`. -/
def trailingBytes (bytes : ByteArray) (e : Nat) : Nat :=
  if allWhiteFrom bytes e then 0 else bytes.size - e

/-! ## Per signature -/

/-- The established coverage of one signature. -/
structure Coverage where
  /-- The well-formed `/ByteRange [0 a b c]`, as `(a, b, c)`. -/
  range : Nat × Nat × Nat
  /-- Sections in the file's cross-reference chain. -/
  sections : Nat
  /-- Sections covered: the oldest `covered` sections (revisions `0..covered-1`). -/
  covered : Nat
  /-- The objects added, changed or freed after signing (`sigCoverage`). -/
  changes : List (Nat × ChangeKind)
  /-- The trailer entries changed after signing (`trailerChanges`, task 14.19). -/
  trailer : List TrailerChange
  /-- Bytes after the covered prefix, `0` when only whitespace follows it (`trailingBytes`,
  task 14.20). -/
  trailing : Nat

/-- **Check one signature field** of the displayed document `d` (chain `revs`): locate its
dictionary, check `/ByteRange`, and compute the coverage of the covered prefix: the object
changes, the trailer changes and the bytes after the prefix. -/
def checkField (limits : Limits) (revs : List Revision) (d : OpenDoc) (f : SigField) :
    Except Flaw Coverage :=
  match f.value with
  | .ref n g =>
    match Doc.resolve d limits (.ref n g) with
    | .ok (.dict sd) =>
      match Dict.get? sd nameByteRange with
      | none => .error .byteRangeMissing
      | some brRaw =>
        let br := match Doc.resolve d limits brRaw with
          | .ok o => o
          | .error _ => .null
        match checkRange d.bytes.size (locateContents d n g) br with
        | .error fl => .error fl
        | .ok (a, b, c) =>
          match coverageDoc limits d.bytes revs (b + c) with
          | .error fl => .error fl
          | .ok (k, dP) =>
            .ok ⟨(a, b, c), revs.length, k, sigCoverage limits d dP, trailerChanges d dP,
              trailingBytes d.bytes (b + c)⟩
    | _ => .error .notSigDict
  | _ => .error .notIndirect

/-- One signature field and the outcome of its structural check. -/
structure SigReport where
  /-- The field. -/
  field : SigField
  /-- Its coverage, or why it could not be established. -/
  result : Except Flaw Coverage

/-- **Entry point.** The signature fields of `bytes` with their coverage. The file must open
on the strict path (a repaired file has no trustworthy revision structure). -/
def verifyCoverage (limits : Limits) (bytes : ByteArray) : Except Error (List SigReport) :=
  match Xref.Chain.loadChain limits bytes with
  | .error e => .error e
  | .ok revs =>
    match Open.strictOpen limits bytes with
    | .error e => .error e
    | .ok d => .ok ((harvest d limits).map fun f => ⟨f, checkField limits revs d f⟩)

/-! ## Tests -/

private def bs (s : String) : ByteArray := s.toUTF8

private def isOk {α : Type} : Except Flaw α → Bool
  | .ok _ => true
  | .error _ => false

private def tagOf {α : Type} : Except Flaw α → String
  | .ok _ => "ok"
  | .error f => f.tag

private def rng (xs : List Int) : PdfObject := .array (xs.map .int)

#guard tagOf (checkRange 100 (some (10, 20)) (rng [0, 10, 20, 80])) == "ok"
#guard tagOf (checkRange 100 (some (10, 20)) (rng [0, 10, 20, 81])) == "past-eof"
#guard tagOf (checkRange 100 (some (10, 20)) (rng [0, 10, 9, 80])) == "overlap"
#guard tagOf (checkRange 100 (some (10, 20)) (rng [0, 11, 20, 80])) == "gap-not-contents"
#guard tagOf (checkRange 100 (some (10, 20)) (rng [0, 10, 20, 70, 90, 10])) == "byterange-shape"
#guard tagOf (checkRange 100 (some (10, 20)) (rng [0, -10, 20, 80])) == "byterange-negative"
#guard tagOf (checkRange 100 (some (10, 20)) (rng [1, 10, 20, 80])) == "byterange-start"
#guard tagOf (checkRange 100 none (rng [0, 10, 20, 80])) == "contents-unlocatable"
#guard tagOf (checkRange 100 (some (10, 10)) (rng [0, 10, 10, 80])) == "gap-not-contents"
#guard tagOf (checkRange 100 (some (10, 20)) (.array [.int 0, .int 10, .real ⟨20, 0⟩, .int 80])) ==
  "byterange-shape"

#guard endsAtEof (bs "x\n%%EOF")
#guard endsAtEof (bs "x\n%%EOF\n")
#guard endsAtEof (bs "x\n%%EOF\r")
#guard endsAtEof (bs "x\n%%EOF\r\n")
#guard !endsAtEof (bs "x\n%%EOF\n\n")
#guard !endsAtEof (bs "x\n%%EOF \n")
#guard !endsAtEof (bs "x\n%%EO")
#guard !endsAtEof (bs "%%EOF trailing")

-- the /Contents walk: nested values, references and decoys before the key
#guard findContents (bs "<< /A [1 2 <00>] /B << /Contents <11> >> /C 1 0 R /Contents <ab12> >>")
  100 2 .key == some (60, 66)
#guard findContents (bs "<< /Type /Contents /Contents <ab> >>") 100 2 .key == some (29, 33)
#guard findContents (bs "<< /Contents (ab) >>") 100 2 .key == none
#guard findContents (bs "<< /A 1 >>") 100 2 .key == none
#guard isOk (parseRange (rng [0, 1, 2, 3]))

#guard allWhiteFrom (bs "x\n%%EOF\n \r\n") 7
#guard !allWhiteFrom (bs "x\n%%EOF\n x") 7
#guard allWhiteFrom (bs "abc") 3 && allWhiteFrom (bs "abc") 9
#guard trailingBytes (bs "%%EOF\nxref") 6 == 4 && trailingBytes (bs "%%EOF\n\n") 6 == 0
#guard (TrailerChange.text ⟨.root, some (.ref 1 0), some (.ref 11 0)⟩) ==
  "trailer /Root: 1 0 R → 11 0 R"
#guard (TrailerChange.text ⟨.info, some (.ref 7 0), none⟩) == "trailer /Info: 7 0 R → absent"

end SafePdf.Core.Sig.Coverage
