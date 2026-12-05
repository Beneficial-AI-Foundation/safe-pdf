import Std.Data.TreeMap
import SafePdf.Core.Lex
import SafePdf.Core.Font.Encoding

/-!
# ToUnicode CMaps (Plan.md §6 Phase 6, task 6.5; ISO 32000-2 §9.10.3, §9.7.6.2)

A total, bounded parser for the CMap programs of a font's `/ToUnicode` stream (and, for their
`codespacerange` only, of embedded Type0 `/Encoding` CMaps), and the decoding of a shown
string into character codes and Unicode text. The format is a PostScript subset (Adobe Technical
Note #5014 and #5411); this module does not run PostScript: it scans the token stream for the
four operator groups text extraction needs.

## Tokens

The PDF lexer `Core.Lex.next` fits the CMap syntax (hex strings, names, numbers, `[ ]`,
`<< >>`, keywords). It is run leniently (`tokenize`): a lexical error skips one byte past the
offending token's start and lexing continues, so a broken CMap never fails, it only loses the
damaged entries. At most `maxTokens` tokens are read (2²⁰; the input is already bounded by
`Limits.maxDecodedStreamBytes`), so the work is linear in `min(size, maxTokens)`. Since a
lexical error resumes one byte later, every unterminated literal string `(` used to be scanned to
the end of the input (fuzz finding F6, quadratic); `tokenize` runs `tokenizeAuxT`, which lexes
with `Lex.nextA` (after the first unterminated string, `Lex.nextT`: an unterminated `(` is
answered from a literal-end table built once, task 13.47), and `tokenizeAuxT_eq` proves it equal
to the reference loop `tokenizeAux`. A malformed number run (`++++…`) was quadratic the same way
(each resume one byte later re-reads the rest of the run); after a `badNumber` error
`tokenizeAuxT` jumps to `Lex.badEnd` at once, charging one token of fuel per skipped position, so
the tokens are the reference loop's (`tokenizeAux_skip`, task 13.52).

## Operators

* `n begincodespacerange <lo> <hi> … endcodespacerange`: a code range of `lo.length` bytes
  (1–4; ranges with mismatched or longer bounds are dropped). Ranges are per-byte rectangles
  (§9.7.6.2): byte `i` of a code must lie in `lo[i]..hi[i]`.
* `n beginbfchar <src> <dst> … endbfchar`: `dst` is a hex string in UTF-16BE (surrogate pairs
  combined; a lone surrogate becomes U+FFFD; a one-byte destination is taken as a Latin-1
  character), or a glyph name (mapped by the Adobe Glyph List, `glyphToUnicode`).
* `n beginbfrange <lo> <hi> <dst> … endbfrange`: code `c` in `lo..hi` (as big-endian numbers
  of equal length) maps to `dst` with its value increased by `c − lo` (the "increment of the
  last byte" of §9.10.3, carrying into the previous bytes when it overflows, as producers that
  exceed one byte expect); the array form `<lo> <hi> [<d₀> <d₁> …]` maps `lo + i` to `dᵢ`.
* `/Name usecmap`: recorded (`CMap.usecmap`) but not followed — predefined CMaps are known
  by name only and nothing external is loaded.
* Everything else (`begincmap`, `CIDSystemInfo`, `cidrange`, `notdefrange`, …) is skipped.

## Caps

At most `maxEntries` (2¹⁷) entries (codespace ranges, `bfchar`s and `bfrange`s together); later
entries are dropped and `CMap.truncated` is set. Ranges are stored, never expanded, so a range
`<00000000> <FFFFFFFF>` costs one entry. Both caps are module constants: `Limits` has no
font-specific fields (the orchestrator may move them there).

## Decoding

`CMap.codes` splits a string into codes (§9.7.6.2): at each position the shortest
codespace range of length `n` that matches the next `n` bytes wins; if none matches, the
shortest codespace length is taken (a partial match); without any codespace, the length of the
first `bfchar`/`bfrange` source, else 1. Each code has 1–4 bytes, never runs past the input,
and the codes concatenate back to the input (`codes_flatten`). `CMap.lookup` looks a code up
in the `bfchar` table (built once, binary search), then in the ranges: the first range in file
order that maps the code wins, overlapping or not. A shown string is split by `CMap.codesOf`
(task 13.69: `m.codes (byteList a)`, compiled as a loop over the array, `codesOf_eq_impl`).

## Duplicate codes (task 13.48)

When the `bfchar` entries map one code more than once, the **last entry in file order wins**
(Decisions, task 13.48). `buildTable` inserts the entries in file order into a `Std.TreeMap`
(a later insert of a key overwrites) and lists it, one entry per code sorted by key:
`O(n log n)`, also when all entries share one code (the `Array.qsort` before was quadratic
there, and the duplicate it kept depended on the sort). `binSearch_buildTable` proves the table's
binary search equal to the plain rule `lastChar` (`chars.reverse.find?`), so
`CMap.lookupSpec` = last `bfchar`, else the first range, holds for every parsed CMap
(`parse_lookup_spec`). A `bfchar` answers before any `bfrange`, wherever the two stand in the
file (unchanged).

## Linear parsing and indexed lookups (task 13.39)

The definitions before task 13.39 are kept as the specifications: `parseTokensSpec` (each entry
appended at the end of its list, the cap counted from the lists: quadratic), `lookupList` (a scan
of every range per code), `codeLenList` (a scan of every codespace range per code),
`codesList`, `decodeList`. `parseTokens` accumulates the entries in reverse with a counter
(`Acc`; `parseTokens_eq`). It also builds two indexes (`CMap.withIndex`):

* `RangeIndex`: each range's codes form a half-open key interval `BfRange.keyIv` (length and
  value; an array range ends at the end of its array, where the scan moves on to the next
  range). The bounds are sorted into a grid and a segment tree over the grid cells holds, per
  node, the least range index covering the node. A lookup binary-searches the code's cell and
  takes the least index on its path: `O(log n)`. First-match precedence is the least index.
  `RangeIndex.find_build` proves the answer equal to the scan for every list; the binary
  search itself is not proved, its cell is checked (`cellOk`) and a failed check scans.
* `CsIndex`: the distinct codespace ranges per length 1–4 (`CsIndex.has_build`).

`lookup_eq_list`, `codeLen_eq_list`, `codes_eq_list`, `decode_eq_list` hold for every indexed
CMap (`CMap.Indexed`), hence `parse_lookup`, `parse_codeLen`, `parse_decode` for every parsed
one. A repeated codespace range is kept once, but many *distinct* codespace ranges of one
length are still scanned per code (they are per-byte rectangles; there is no index over them).

## Theorems

`tokenize_length_le` (at most `maxTokens` tokens), `parse_entries_le_tokens` (entries ≤ tokens
read) and `parse_entries_le_max`, `codes_flatten` and `decode_flatten` (decoding consumes the
input exactly), `codes_ne_nil` (every code is non-empty). `parse` is total by construction
(a fold over a finite token list). Task 13.39: `parseTokens_eq`, `parse_indexed`,
`RangeIndex.find_build`, `STree.build_query`, `lookup_isSome_iff`, `CsIndex.has_build` and the
equalities above. Task 13.47: `tokenizeAuxT_eq`, `tokenize_eq_aux` (task 13.52: also over the
`badNumber` jump, `tokenizeAux_skip`). Task 13.48:
`binSearch_buildTable`, `CMap.lookupList_eq_spec`, `CMap.lookup_eq_spec`, `parse_lookup_spec`,
`keyOf_inj`, `binSearch_some`, `binSearch_isSome`. Task 13.69: `CMap.codeLen_take` (the code
length depends on four bytes), `sliceList_eq`, `CMap.codes_drop`, `CMap.codesGo_eq`,
`CMap.codesOf_eq_impl`.
-/

namespace SafePdf.Core.Font.CMap

open SafePdf

/-! ## Tokens -/

/-- Maximum number of tokens read from one CMap stream. -/
def maxTokens : Nat := 1 <<< 20

/-- Maximum number of entries (codespace ranges, `bfchar`s, `bfrange`s) kept per CMap. -/
def maxEntries : Nat := 1 <<< 17

/-- Lenient lexing with fuel: at most `fuel` tokens; a lexical error skips past the offending
byte. **Reference** loop (`Lex.next`): each unterminated `(` is scanned to the end of the input,
so `n` of them cost `n` times the input (fuzz finding F6); `tokenizeAuxT` is the loop `tokenize`
runs (`tokenizeAuxT_eq`). -/
def tokenizeAux (bytes : ByteArray) : Nat → Nat → List Token → List Token
  | 0, _, acc => acc.reverse
  | fuel + 1, pos, acc =>
    match Lex.next bytes pos with
    | .ok none => acc.reverse
    | .ok (some (t, pos')) => tokenizeAux bytes fuel pos' (t :: acc)
    | .error e =>
      if bytes.size ≤ pos then acc.reverse
      else tokenizeAux bytes fuel (max (pos + 1) (e.offset + 1)) acc

/-- **Skipping a run of `badNumber` errors.** If the `c` positions from `k` are each a
`badNumber` error at that position, the reference loop spends one step on each and resumes
after them. -/
theorem tokenizeAux_skip (bytes : ByteArray) : ∀ (c fuel k : Nat) (acc : List Token),
    (∀ i, i < c → Lex.next bytes (k + i) = .error ⟨k + i, .badNumber⟩) →
      tokenizeAux bytes fuel k acc =
        if fuel ≤ c then acc.reverse else tokenizeAux bytes (fuel - c) (k + c) acc
  | 0, fuel, k, acc, _ => by
    cases fuel with
    | zero => rfl
    | succ f => simp
  | c + 1, 0, k, acc, _ => by simp [tokenizeAux]
  | c + 1, f + 1, k, acc, hb => by
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hk : ¬ bytes.size ≤ k := fun hle => by rw [Lex.next_ge hle] at h0; cases h0
    rw [tokenizeAux, h0]
    simp only [hk, ite_false, Nat.max_self]
    rw [tokenizeAux_skip bytes c f (k + 1) acc
      (fun i hi => by rw [show k + 1 + i = k + (i + 1) by omega]; exact hb (i + 1) (by omega))]
    simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right, Nat.add_right_comm k 1 c,
      Nat.add_assoc]

/-- `tokenizeAux` with the literal-end table `tb` (task 13.47): lexes with `Lex.nextA`, armed by
the first unterminated literal string, so every later unterminated `(` is answered from the
table instead of being scanned again. Task 13.52: after a `badNumber` error it jumps over the
rest of the malformed run at once (`Lex.badEnd`, one step charged per skipped position), so a
run like `++++…` is read a constant number of times instead of once per byte. -/
def tokenizeAuxT (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes)) (armed : Bool)
    (fuel pos : Nat) (acc : List Token) : List Token :=
  match fuel with
  | 0 => acc.reverse
  | fuel + 1 =>
    match Lex.nextA bytes tb armed pos with
    | .ok none => acc.reverse
    | .ok (some (t, pos')) => tokenizeAuxT bytes tb armed fuel pos' (t :: acc)
    | .error e =>
      if bytes.size ≤ pos then acc.reverse
      else
        let q := max (pos + 1) (e.offset + 1)
        if e.kind == .badNumber then
          let c := Lex.badEnd bytes q - q
          if fuel ≤ c then acc.reverse
          else tokenizeAuxT bytes tb armed (fuel - c) (q + c) acc
        else tokenizeAuxT bytes tb (armed || e.kind == .unterminatedString) fuel q acc
termination_by fuel

/-- `tokenizeAuxT` is the reference loop `tokenizeAux`, whatever the table and arming. -/
theorem tokenizeAuxT_eq (bytes : ByteArray) (tb : Thunk (Lex.LitTable bytes)) :
    ∀ (armed : Bool) (fuel pos : Nat) (acc : List Token),
      tokenizeAuxT bytes tb armed fuel pos acc = tokenizeAux bytes fuel pos acc := by
  intro armed fuel
  induction fuel using Nat.strongRecOn generalizing armed with
  | _ fuel ih =>
    intro pos acc
    cases fuel with
    | zero => rw [tokenizeAuxT, tokenizeAux]
    | succ fuel =>
      rw [tokenizeAuxT, tokenizeAux, Lex.nextA_eq]
      split
      · rfl
      · exact ih fuel (by omega) _ _ _
      · split
        · rfl
        · rename_i e _ _
          simp only
          split
          · have hs := tokenizeAux_skip bytes
              (Lex.badEnd bytes (max (pos + 1) (e.offset + 1)) - max (pos + 1) (e.offset + 1))
              fuel (max (pos + 1) (e.offset + 1)) acc
              (fun i hi => Lex.badEnd_bad bytes (max (pos + 1) (e.offset + 1))
                (max (pos + 1) (e.offset + 1) + i) (by omega) (by omega))
            rw [hs]
            split
            · rfl
            · exact ih _ (by omega) _ _ _
          · exact ih fuel (by omega) _ _ _

/-- The tokens of a CMap program (at most `maxTokens`), errors skipped. -/
def tokenize (bytes : ByteArray) : List Token :=
  tokenizeAuxT bytes (Lex.LitTable.lazy bytes) false maxTokens 0 []

/-- `tokenize` is the reference loop from the start. -/
theorem tokenize_eq_aux (bytes : ByteArray) : tokenize bytes = tokenizeAux bytes maxTokens 0 [] :=
  tokenizeAuxT_eq bytes _ false maxTokens 0 []

/-- `tokenizeAux` adds at most `fuel` tokens. -/
theorem tokenizeAux_length_le (bytes : ByteArray) :
    ∀ (fuel pos : Nat) (acc : List Token),
      (tokenizeAux bytes fuel pos acc).length ≤ fuel + acc.length
  | 0, _, acc => by simp [tokenizeAux]
  | fuel + 1, pos, acc => by
    unfold tokenizeAux
    split
    · simp
    · rename_i t pos' _
      have := tokenizeAux_length_le bytes fuel pos' (t :: acc)
      simp at this ⊢; omega
    · split
      · simp
      · rename_i e _ _
        have := tokenizeAux_length_le bytes fuel (max (pos + 1) (e.offset + 1)) acc
        omega

/-- At most `maxTokens` tokens are produced. -/
theorem tokenize_length_le (bytes : ByteArray) : (tokenize bytes).length ≤ maxTokens := by
  have := tokenizeAux_length_le bytes maxTokens 0 []
  simpa [tokenize_eq_aux] using this

/-! ## Unicode destinations -/

/-- The replacement character U+FFFD. -/
def replacement : Char := Char.ofNat 0xFFFD

/-- Decode UTF-16BE (§9.10.3): surrogate pairs combined, a lone surrogate is U+FFFD, a single
trailing byte is a Latin-1 character. -/
def utf16 : List UInt8 → List Char
  | [] => []
  | [b] => [Char.ofNat b.toNat]
  | h :: l :: rest =>
    let u := h.toNat * 256 + l.toNat
    if 0xD800 ≤ u ∧ u ≤ 0xDBFF then
      match hr : rest with
      | h2 :: l2 :: rest' =>
        let u2 := h2.toNat * 256 + l2.toNat
        if 0xDC00 ≤ u2 ∧ u2 ≤ 0xDFFF then
          Char.ofNat (0x10000 + (u - 0xD800) * 1024 + (u2 - 0xDC00)) :: utf16 rest'
        else replacement :: utf16 rest
      | _ => replacement :: utf16 rest
    else if 0xDC00 ≤ u ∧ u ≤ 0xDFFF then replacement :: utf16 rest
    else Char.ofNat u :: utf16 rest
termination_by bs => bs.length
decreasing_by all_goals (simp_wf; (try subst hr); (try simp); (try omega))

/-- A UTF-16BE destination string as text. -/
def ofUtf16 (bs : List UInt8) : String := String.ofList (utf16 bs)

/-- Big-endian value of a byte string. -/
def beValue (bs : List UInt8) : Nat := bs.foldl (fun a b => a * 256 + b.toNat) 0

/-- `n` as a big-endian byte string of length `len` (mod 256^len). -/
def beBytes (len n : Nat) : List UInt8 :=
  (List.range len).reverse.map fun i => UInt8.ofNat ((n / 256 ^ i) % 256)

/-- A lookup key unique per byte string (a leading 1 marks the length). -/
def keyOf (bs : List UInt8) : Nat := bs.foldl (fun a b => a * 256 + b.toNat) 1

/-! ## The CMap -/

/-- A codespace range: per-byte bounds, `lo.length = hi.length ∈ 1..4`. -/
structure CodeRange where
  /-- Low bytes. -/
  lo : List UInt8
  /-- High bytes. -/
  hi : List UInt8
  deriving Repr, Inhabited, DecidableEq

/-- The destination of a `bfrange`. -/
inductive RangeDst where
  /-- A UTF-16BE base string, incremented by the code's offset. -/
  | base (bytes : List UInt8)
  /-- The array form: one destination per code. -/
  | array (dsts : Array String)
  deriving Repr, Inhabited

/-- A `bfrange` entry. -/
structure BfRange where
  /-- First code. -/
  lo : List UInt8
  /-- Last code (same length as `lo`). -/
  hi : List UInt8
  /-- Destination. -/
  dst : RangeDst
  deriving Repr, Inhabited

/-- A segment tree over the cells `[lo, hi)` of a grid (task 13.39): a node holds the least
index of the intervals that cover its whole cell range, its children split the range at the
middle (`STree.build`, `STree.query`). -/
inductive STree where
  /-- No interval reaches below this point. -/
  | leaf
  /-- The least index of the intervals covering the node's cells, and the two halves. -/
  | node (tag : Option Nat) (l r : STree)
  deriving Repr, Inhabited

/-- The ordered index of a CMap's `bfrange`s (task 13.39; `RangeIndex.build`,
`RangeIndex.find`): the ranges as an array, the sorted grid of their key bounds and a segment
tree over the grid cells. Usable only when `ok` (the default index is not, and falls back to the
scan). -/
structure RangeIndex where
  /-- Whether the index answers lookups (built and checked by `RangeIndex.build`). -/
  ok : Bool := false
  /-- The ranges, in file order. -/
  arr : Array BfRange := #[]
  /-- The interval bounds (`BfRange.keyIv`), sorted, without repetitions. -/
  grid : Array Nat := #[]
  /-- The segment tree over the grid cells. -/
  tree : STree := .leaf
  deriving Repr, Inhabited

/-- The codespace ranges grouped by code length, without repetitions (task 13.39;
`CsIndex.build`, `CsIndex.has`). Usable only when `ok`. -/
structure CsIndex where
  /-- Whether the index answers queries (set by `CsIndex.build`). -/
  ok : Bool := false
  /-- The distinct 1-byte ranges. -/
  b1 : List CodeRange := []
  /-- The distinct 2-byte ranges. -/
  b2 : List CodeRange := []
  /-- The distinct 3-byte ranges. -/
  b3 : List CodeRange := []
  /-- The distinct 4-byte ranges. -/
  b4 : List CodeRange := []
  /-- The shortest codespace length. -/
  minLen : Option Nat := none
  deriving Repr, Inhabited

/-- A parsed ToUnicode CMap. -/
structure CMap where
  /-- Codespace ranges, in file order. -/
  codespace : List CodeRange := []
  /-- `bfchar` entries (source code, Unicode text), in file order. -/
  chars : List (List UInt8 × String) := []
  /-- `bfrange` entries, in file order. -/
  ranges : List BfRange := []
  /-- The name given to `usecmap`, if any (not followed). -/
  usecmap : Option String := none
  /-- Whether entries were dropped at `maxEntries`. -/
  truncated : Bool := false
  /-- `chars` as `(keyOf src, text)`, the last entry per code, sorted by key (built by
  `parse`, `buildTable`). -/
  table : Array (Nat × String) := #[]
  /-- The ordered index of `ranges` (built by `parse`). -/
  rindex : RangeIndex := {}
  /-- The index of `codespace` (built by `parse`). -/
  csIndex : CsIndex := {}
  deriving Repr, Inhabited

/-- Number of stored entries. -/
def CMap.entries (m : CMap) : Nat := m.codespace.length + m.chars.length + m.ranges.length

/-! ## Parsing -/

/-- The operator section being read. -/
inductive Mode where
  /-- Outside any section. -/
  | none
  /-- `begincodespacerange`. -/
  | codespace
  /-- `beginbfchar`. -/
  | bfchar
  /-- `beginbfrange`. -/
  | bfrange
  deriving Repr, Inhabited, DecidableEq


/-- One parsed entry, applied to the CMap under the cap. -/
inductive Entry where
  /-- A codespace range. -/
  | cs (r : CodeRange)
  /-- A `bfchar`. -/
  | ch (src : List UInt8) (dst : String)
  /-- A `bfrange`. -/
  | rg (r : BfRange)
  /-- A `usecmap` name. -/
  | use (n : String)

/-- Scanner state: the section and pending operands (no entries: those live in `PState`). -/
structure SState where
  /-- Current section. -/
  mode : Mode := .none
  /-- Pending code operands (at most two, most recent first). -/
  codes : List (List UInt8) := []
  /-- Inside the array of an array-form `bfrange`: its elements so far (reversed). -/
  arr : Option (List String) := none
  /-- The previous token (for `usecmap`). -/
  prev : Option Token := none
  deriving Inhabited

/-- Parser state: scanner state and the CMap built so far (`table` empty until the end). -/
structure PState where
  /-- Scanner state. -/
  s : SState := {}
  /-- The CMap so far. -/
  cmap : CMap := {}
  deriving Inhabited

/-- The bytes of a string token. -/
def strBytes? : Token → Option (List UInt8)
  | .hexString b => some (byteList b)
  | .litString b => some (byteList b)
  | _ => none

/-- A `bfchar`/array destination: UTF-16BE string, or a glyph name. -/
def dstText? : Token → Option String
  | .hexString b => some (ofUtf16 (byteList b))
  | .litString b => some (ofUtf16 (byteList b))
  | .name n => some ((glyphToUnicode (glyphNameOf n.bytes)).getD (String.ofList [replacement]))
  | _ => none

/-- Whether a source code has an acceptable length (1–4 bytes). -/
def okCode (bs : List UInt8) : Bool := 1 ≤ bs.length && bs.length ≤ 4

/-- Keyword bytes. -/
def kw (s : String) : List UInt8 := s.toUTF8.toList

/-- A range entry when its bounds are acceptable. -/
def rangeEntry (lo hi : List UInt8) (d : RangeDst) : Option Entry :=
  if lo.length == hi.length && okCode lo then some (.rg ⟨lo, hi, d⟩) else none

/-- A keyword. -/
def scanKw (s : SState) (k : List UInt8) : SState × Option Entry :=
  if k == kw "begincodespacerange" then ({ s with mode := .codespace, codes := [], arr := none }, none)
  else if k == kw "beginbfchar" then ({ s with mode := .bfchar, codes := [], arr := none }, none)
  else if k == kw "beginbfrange" then ({ s with mode := .bfrange, codes := [], arr := none }, none)
  else if k == kw "endcodespacerange" || k == kw "endbfchar" || k == kw "endbfrange" then
    ({ s with mode := .none, codes := [], arr := none }, none)
  else if k == kw "usecmap" then
    match s.prev with
    | some (.name n) => (s, some (.use (glyphNameOf n.bytes)))
    | _ => (s, none)
  else (s, none)

/-- An operand inside a section (not in an array). -/
def scanOperand (s : SState) (t : Token) : SState × Option Entry :=
  match s.mode with
  | .none => (s, none)
  | .codespace =>
    match strBytes? t, s.codes with
    | some hi, [lo] =>
      if lo.length == hi.length && okCode lo then ({ s with codes := [] }, some (.cs ⟨lo, hi⟩))
      else ({ s with codes := [] }, none)
    | some lo, _ => ({ s with codes := [lo] }, none)
    | none, _ => ({ s with codes := [] }, none)
  | .bfchar =>
    match s.codes with
    | [src] =>
      match dstText? t with
      | some d => ({ s with codes := [] }, if okCode src then some (.ch src d) else none)
      | none => ({ s with codes := [] }, none)
    | _ =>
      match strBytes? t with
      | some b => ({ s with codes := [b] }, none)
      | none => ({ s with codes := [] }, none)
  | .bfrange =>
    match s.codes with
    | [hi, lo] =>
      match strBytes? t with
      | some d => ({ s with codes := [] }, rangeEntry lo hi (.base d))
      | none => ({ s with codes := [] }, none)
    | [lo] =>
      match strBytes? t with
      | some hi => ({ s with codes := [hi, lo] }, none)
      | none => ({ s with codes := [] }, none)
    | _ =>
      match strBytes? t with
      | some lo => ({ s with codes := [lo] }, none)
      | none => ({ s with codes := [] }, none)

/-- One token: the new scanner state and at most one entry. -/
def scan (s : SState) (t : Token) : SState × Option Entry :=
  match t with
  | .keyword k => scanKw s k
  | .arrayOpen =>
    if s.mode == .bfrange && s.codes.length == 2 then ({ s with arr := some [] }, none)
    else (s, none)
  | .arrayClose =>
    match s.mode, s.arr, s.codes with
    | .bfrange, some ds, [hi, lo] =>
      ({ s with arr := none, codes := [] }, rangeEntry lo hi (.array ds.reverse.toArray))
    | _, _, _ => ({ s with arr := none, codes := [] }, none)
  | t =>
    match s.arr with
    | some ds =>
      match dstText? t with
      | some d => ({ s with arr := some (d :: ds) }, none)
      | none => (s, none)
    | none => scanOperand s t

/-- Add an entry to the CMap when under the cap, else set `truncated`. -/
def addEntry (m : CMap) : Option Entry → CMap
  | none => m
  | some (.use n) => { m with usecmap := some n }
  | some e =>
    if m.entries < maxEntries then
      match e with
      | .cs r => { m with codespace := m.codespace ++ [r] }
      | .ch src d => { m with chars := m.chars ++ [(src, d)] }
      | .rg r => { m with ranges := m.ranges ++ [r] }
      | .use n => { m with usecmap := some n }
    else { m with truncated := true }

/-- One parser step. -/
def step (st : PState) (t : Token) : PState :=
  ⟨{ (scan st.s t).1 with prev := some t }, addEntry st.cmap (scan st.s t).2⟩

/-- The `bfchar` lookup table: one entry `(keyOf src, text)` per distinct source code, the
**last** entry of that code in file order (Decisions, task 13.48), sorted by key. Built by
inserting the entries in file order into an ordered map, where a later insert of a key
overwrites the earlier one: `O(n log n)` for `n` entries, also when they all share one code
(the `Array.qsort` used before was quadratic there, and which duplicate it kept depended on the
sort). `binSearch_buildTable` proves a lookup equal to `lastChar`. -/
def buildTable (chars : List (List UInt8 × String)) : Array (Nat × String) :=
  (chars.foldl (fun t e => t.insert (keyOf e.1) e.2) (∅ : Std.TreeMap Nat String compare)).toArray

/-- **Specification** of `parseTokens` (the definition before task 13.39): the fold of `step`,
whose `addEntry` appends each entry at the end of its list and counts the lists against the cap,
so entry `n` costs `O(n)`. `parseTokens_eq` relates the two. -/
def parseTokensSpec (ts : List Token) : CMap :=
  let m := (ts.foldl step {}).cmap
  { m with table := buildTable m.chars }

/-! ### Accumulating parser (task 13.39)

`Acc` keeps the entries of each kind in reverse (a cons per entry) with a counter for the cap;
`Acc.cmap` reverses them once at the end. `Acc.Rel` relates it to the specification's `PState`
step by step (`Acc.step_rel`), so the fold builds the same CMap (`foldl_acc`). -/

/-- Parser accumulator: scanner state, the entries of each kind in reverse file order, and
their number. -/
structure Acc where
  /-- Scanner state. -/
  s : SState := {}
  /-- Codespace ranges, last first. -/
  cs : List CodeRange := []
  /-- `bfchar` entries, last first. -/
  chars : List (List UInt8 × String) := []
  /-- `bfrange` entries, last first. -/
  ranges : List BfRange := []
  /-- Number of entries kept. -/
  n : Nat := 0
  /-- The `usecmap` name, if any. -/
  usecmap : Option String := none
  /-- Whether entries were dropped at `maxEntries`. -/
  truncated : Bool := false
  deriving Inhabited

/-- Add an entry under the cap (as `addEntry`, in constant time). -/
def Acc.add (a : Acc) : Option Entry → Acc
  | none => a
  | some (.use n) => { a with usecmap := some n }
  | some e =>
    if a.n < maxEntries then
      match e with
      | .cs r => { a with cs := r :: a.cs, n := a.n + 1 }
      | .ch src d => { a with chars := (src, d) :: a.chars, n := a.n + 1 }
      | .rg r => { a with ranges := r :: a.ranges, n := a.n + 1 }
      | .use u => { a with usecmap := some u }
    else { a with truncated := true }

/-- One parser step (as `step`). -/
def Acc.step (a : Acc) (t : Token) : Acc :=
  let r := scan a.s t
  let a' := a.add r.2
  { a' with s := { r.1 with prev := some t } }

/-- The CMap of an accumulator: the entry lists in file order (no table, no index). -/
def Acc.cmap (a : Acc) : CMap :=
  { codespace := a.cs.reverse, chars := a.chars.reverse, ranges := a.ranges.reverse,
    usecmap := a.usecmap, truncated := a.truncated }

/-- An accumulator stands for a specification state. -/
def Acc.Rel (a : Acc) (st : PState) : Prop :=
  a.s = st.s ∧ a.cmap = st.cmap ∧ a.n = st.cmap.entries

/-- `Acc.add` computes `addEntry` on the accumulator's CMap, and its counter. -/
theorem Acc.add_cmap (a : Acc) (m : CMap) (hm : a.cmap = m) (hn : a.n = m.entries)
    (e : Option Entry) :
    (a.add e).cmap = addEntry m e ∧ (a.add e).n = (addEntry m e).entries ∧ (a.add e).s = a.s := by
  subst hm
  have he : a.cmap.entries = a.cs.length + a.chars.length + a.ranges.length := by
    simp [Acc.cmap, CMap.entries]
  rcases e with _ | e
  · simp [Acc.add, addEntry, hn]
  · have h'' : (a.cs.length + a.chars.length + a.ranges.length < maxEntries) ↔
        a.n < maxEntries := by omega
    cases e <;> by_cases h : a.n < maxEntries <;>
      (simp [Acc.add, addEntry, h, h'', Acc.cmap, CMap.entries]; try omega)

/-- One step keeps the relation. -/
theorem Acc.step_rel (a : Acc) (st : PState) (t : Token) (h : a.Rel st) :
    (a.step t).Rel (SafePdf.Core.Font.CMap.step st t) := by
  obtain ⟨hs, hm, hn⟩ := h
  obtain ⟨h1, h2, _⟩ := Acc.add_cmap a st.cmap hm hn (scan a.s t).2
  refine ⟨?_, ?_, ?_⟩
  · simp only [Acc.step, hs]; rfl
  · have : (a.step t).cmap = (a.add (scan a.s t).2).cmap := by
      simp [Acc.step, Acc.cmap]
    rw [this, h1, hs]; rfl
  · have : (a.step t).n = (a.add (scan a.s t).2).n := by simp [Acc.step]
    rw [this, h2, hs]; rfl

/-- The accumulating fold builds the specification's CMap. -/
theorem foldl_acc (ts : List Token) :
    ∀ (a : Acc) (st : PState), a.Rel st → (ts.foldl Acc.step a).Rel (ts.foldl step st) := by
  induction ts with
  | nil => intro a st h; exact h
  | cons t ts ih => intro a st h; exact ih _ _ (Acc.step_rel a st t h)

/-! ### Index construction (task 13.39) -/

/-- `2³²`: the value of every code of at most four bytes is smaller. (`noinline`: a literal of
`2³²` or more inlined into a function body is parsed from decimal on every call.) -/
@[noinline] def codeBound : Nat := 4294967296

/-- `2³³`, the size of a key block (`keyLV`). -/
@[noinline] def keyBlock : Nat := 8589934592

/-- The key of value `v` of an `L`-byte code: lengths occupy disjoint blocks of `2³³` keys, so
an interval of one length never meets a code of another. -/
def keyLV (L v : Nat) : Nat := L * keyBlock + v

/-- One past the last value a `bfrange` maps: `hi + 1`, or for the array form the end of the
array when it is shorter than the range (`BfRange.lookup` returns `none` past it). -/
def BfRange.endV (r : BfRange) : Nat :=
  match r.dst with
  | .base _ => beValue r.hi + 1
  | .array ds => min (beValue r.hi + 1) (beValue r.lo + ds.size)

/-- The half-open key interval of the codes a `bfrange` maps (`lookup_isSome_iff`). -/
def BfRange.keyIv (r : BfRange) : Nat × Nat :=
  (keyLV r.lo.length (beValue r.lo), keyLV r.lo.length (min r.endV codeBound))

/-- The non-empty key intervals of `rs` with their indices (from `i`), prepended to `acc`
(in reverse; the order does not matter). -/
def keyIvs : List (Nat × Nat × Nat) → Nat → List BfRange → List (Nat × Nat × Nat)
  | acc, _, [] => acc
  | acc, i, r :: rs =>
    keyIvs (if r.keyIv.1 < r.keyIv.2 then (r.keyIv.1, r.keyIv.2, i) :: acc else acc) (i + 1) rs

/-- Push the elements of a sorted list, skipping repetitions. -/
def dedupSorted : Array Nat → List Nat → Array Nat
  | acc, [] => acc
  | acc, x :: xs => dedupSorted (if acc.back? == some x then acc else acc.push x) xs

/-- The grid: the interval bounds, sorted, without repetitions. Nothing is proved about it:
`RangeIndex.build` checks that it is sorted and holds every bound (`ok`). -/
def gridOf (ivs : List (Nat × Nat × Nat)) : Array Nat :=
  dedupSorted #[] ((ivs.foldl (fun acc x => x.1 :: x.2.1 :: acc) []).mergeSort
    fun a b => decide (a ≤ b))

/-- Whether a list is sorted (non-decreasing). -/
def monoL : List Nat → Bool
  | a :: b :: t => decide (a ≤ b) && monoL (b :: t)
  | _ => true

/-- Binary search in a sorted grid: the last cell `j ∈ [lo, hi)` with `g[j] ≤ v` when
`g[lo] ≤ v` (unproved; every use checks the cell it returns). -/
def lastLEGo (g : Array Nat) (v : Nat) (lo hi : Nat) : Nat :=
  if _h : lo + 1 < hi then
    match g[(lo + hi) / 2]? with
    | some x => if x ≤ v then lastLEGo g v ((lo + hi) / 2) hi else lastLEGo g v lo ((lo + hi) / 2)
    | none => lo
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Whether `x` covers the whole cell range `[lo, hi)`. -/
def fullAt (lo hi : Nat) (x : Nat × Nat × Nat) : Bool := x.1 ≤ lo && hi ≤ x.2.1

/-- Whether `x` meets the cell range `[lo, hi)` without covering it. -/
def partAt (lo hi : Nat) (x : Nat × Nat × Nat) : Bool :=
  !fullAt lo hi x && (x.1 < hi && lo < x.2.1)

/-- Whether interval `x` (cells `[x.1, x.2.1)`) covers cell `j`. -/
def covers (j : Nat) (x : Nat × Nat × Nat) : Bool := x.1 ≤ j && j < x.2.1

/-- The segment tree of the intervals `ivs` (cells `[s, e)`, index) over the cells `[lo, hi)`.
An interval is passed down only where it covers part of a node, so it reaches `O(log n)` nodes
per level boundary: building is `O(n log n)` for `n` intervals over `O(n)` cells. -/
def STree.build (lo hi : Nat) (ivs : List (Nat × Nat × Nat)) : STree :=
  let tag := ((ivs.filter (fullAt lo hi)).map (·.2.2)).min?
  if h : lo + 1 < hi then
    let part := ivs.filter (partAt lo hi)
    if part.isEmpty then .node tag .leaf .leaf
    else .node tag (build lo ((lo + hi) / 2) part) (build ((lo + hi) / 2) hi part)
  else .node tag .leaf .leaf
termination_by hi - lo
decreasing_by all_goals omega

/-- The least of two optional indices. -/
def omin : Option Nat → Option Nat → Option Nat
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

/-- The least index of the intervals covering cell `j` (`STree.build_query`). -/
def STree.query : STree → Nat → Nat → Nat → Option Nat
  | .leaf, _, _, _ => none
  | .node tag l r, lo, hi, j =>
    omin tag (if j < (lo + hi) / 2 then l.query lo ((lo + hi) / 2) j
      else r.query ((lo + hi) / 2) hi j)

/-- Build the range index of `rs`: key intervals, their grid, the segment tree over the grid
cells. `ok` checks what `RangeIndex.find_build` needs: every range has at most four bytes, the
grid is sorted, and the binary search finds every bound in it. -/
def RangeIndex.build (rs : List BfRange) : RangeIndex :=
  let ivs := keyIvs [] 0 rs
  let g := gridOf ivs
  let ok := rs.all (fun r => decide (r.lo.length ≤ 4)) && monoL g.toList &&
    ivs.all fun x => g[lastLEGo g x.1 0 g.size]? == some x.1 &&
      g[lastLEGo g x.2.1 0 g.size]? == some x.2.1
  { ok, arr := rs.toArray, grid := g,
    tree := STree.build 0 g.size
      (ivs.map fun x => (lastLEGo g x.1 0 g.size, lastLEGo g x.2.1 0 g.size, x.2.2)) }

/-- `2⁴⁰`, above `keyOf` of four bytes. -/
@[noinline] def crShift : Nat := 1099511627776

/-- A sort key of a codespace range (only groups repetitions; nothing depends on it). -/
def crKey (r : CodeRange) : Nat := keyOf r.lo * crShift + keyOf r.hi

/-- Prepend the elements of a list to `acc`, skipping an element equal to the previous one
kept (`p`). -/
def dedupCR : Option CodeRange → List CodeRange → List CodeRange → List CodeRange
  | _, acc, [] => acc
  | p, acc, r :: t => if p == some r then dedupCR p acc t else dedupCR (some r) (r :: acc) t

/-- The distinct codespace ranges of length `n`. -/
def CsIndex.bucketOf (cs : List CodeRange) (n : Nat) : List CodeRange :=
  dedupCR none [] ((cs.filter fun r => r.lo.length == n).mergeSort
    fun a b => decide (crKey a ≤ crKey b))

/-- Build the codespace index. -/
def CsIndex.build (cs : List CodeRange) : CsIndex :=
  { ok := true, b1 := CsIndex.bucketOf cs 1, b2 := CsIndex.bucketOf cs 2,
    b3 := CsIndex.bucketOf cs 3, b4 := CsIndex.bucketOf cs 4,
    minLen := (cs.map (·.lo.length)).min? }

/-- A CMap with its indexes built from its lists. -/
def CMap.withIndex (m : CMap) : CMap :=
  { m with rindex := RangeIndex.build m.ranges, csIndex := CsIndex.build m.codespace }

/-- The indexes of `m` are those of its lists (true of every parsed CMap, `parse_indexed`). -/
def CMap.Indexed (m : CMap) : Prop :=
  m.rindex = RangeIndex.build m.ranges ∧ m.csIndex = CsIndex.build m.codespace

/-- Parse a token list. Total (a fold), linear in the tokens (task 13.39; equal to the
specification up to the indexes, `parseTokens_eq`). -/
def parseTokens (ts : List Token) : CMap :=
  let m := (ts.foldl Acc.step {}).cmap
  CMap.withIndex { m with table := buildTable m.chars }

/-- **Entry point.** Parse a (decoded) CMap stream. Never fails. -/
def parse (bytes : ByteArray) : CMap := parseTokens (tokenize bytes)

/-- **The accumulating parser is the specification** with its indexes built. -/
theorem parseTokens_eq (ts : List Token) : parseTokens ts = (parseTokensSpec ts).withIndex := by
  have h := (foldl_acc ts {} {} ⟨rfl, rfl, rfl⟩).2.1
  simp only [parseTokens, parseTokensSpec, h]

/-- Every parsed CMap carries the indexes of its lists. -/
theorem parseTokens_indexed (ts : List Token) : (parseTokens ts).Indexed := by
  rw [parseTokens_eq]; exact ⟨rfl, rfl⟩

/-- Every parsed CMap carries the indexes of its lists. -/
theorem parse_indexed (bytes : ByteArray) : (parse bytes).Indexed := parseTokens_indexed _

/-! ### Entry bounds -/

/-- Adding an entry adds at most one, and never passes the cap. -/
theorem addEntry_entries (m : CMap) (e : Option Entry) :
    (addEntry m e).entries ≤ m.entries + 1 ∧
    (m.entries ≤ maxEntries → (addEntry m e).entries ≤ maxEntries) := by
  unfold addEntry
  split
  · omega
  · simp [CMap.entries]
  · split
    · rename_i h
      split <;> simp [CMap.entries] at * <;> omega
    · simp [CMap.entries]

/-- The invariant of the fold: entries bounded by the tokens read and by the cap. -/
def Inv (k : Nat) (st : PState) : Prop := st.cmap.entries ≤ k ∧ st.cmap.entries ≤ maxEntries

/-- The fold preserves `Inv`, one token at a time. -/
theorem foldl_inv (ts : List Token) :
    ∀ (st : PState) (k : Nat), Inv k st → Inv (k + ts.length) (ts.foldl step st) := by
  induction ts with
  | nil => intro st k h; simpa using h
  | cons t ts ih =>
    intro st k h
    have h1 := addEntry_entries st.cmap (scan st.s t).2
    have h0 := h.1
    have := ih (step st t) (k + 1) ⟨by simp only [step]; omega, by simp only [step]; exact h1.2 h.2⟩
    simp only [List.foldl, List.length_cons]
    rwa [show k + (ts.length + 1) = k + 1 + ts.length by omega]

private theorem inv_init : Inv 0 ({} : PState) := ⟨by simp [CMap.entries], by simp [CMap.entries]⟩

/-- **Entries ≤ tokens**: a CMap never holds more entries than tokens were read. -/
theorem parseTokens_entries_le (ts : List Token) : (parseTokens ts).entries ≤ ts.length := by
  have := (foldl_inv ts {} 0 inv_init).1
  simpa [parseTokens_eq, parseTokensSpec, CMap.withIndex, CMap.entries] using this

/-- **Entries ≤ tokens of the input** (hence ≤ `maxTokens`, `tokenize_length_le`). -/
theorem parse_entries_le_tokens (bytes : ByteArray) :
    (parse bytes).entries ≤ (tokenize bytes).length :=
  parseTokens_entries_le _

/-- **Entry cap**: at most `maxEntries` entries. -/
theorem parse_entries_le_max (bytes : ByteArray) : (parse bytes).entries ≤ maxEntries := by
  have := (foldl_inv (tokenize bytes) {} 0 inv_init).2
  simpa [parse, parseTokens_eq, parseTokensSpec, CMap.withIndex, CMap.entries] using this

/-! ## Decoding -/

/-- Whether the first `r.lo.length` bytes of `bs` fall in the codespace range `r`. -/
def CodeRange.matches (r : CodeRange) (bs : List UInt8) : Bool :=
  let n := r.lo.length
  n ≤ bs.length &&
    ((bs.take n).zip (r.lo.zip r.hi)).all fun (b, lo, hi) => lo ≤ b && b ≤ hi

/-- `CodeRange.matches` without measuring the whole input (task 13.39): `n ≤ bs.length` costs
the length of the rest of the shown string, so splitting a long string was quadratic; the
length of `bs.take n` decides the same in `O(n)` (`matchesF_eq`). -/
def CodeRange.matchesF (r : CodeRange) (bs : List UInt8) : Bool :=
  let n := r.lo.length
  let h := bs.take n
  h.length == n && (h.zip (r.lo.zip r.hi)).all fun (b, lo, hi) => lo ≤ b && b ≤ hi

/-- `matchesF` is `matches`. -/
theorem CodeRange.matchesF_eq (r : CodeRange) (bs : List UInt8) : r.matchesF bs = r.matches bs := by
  simp only [CodeRange.matchesF, CodeRange.matches, List.length_take]
  by_cases h : r.lo.length ≤ bs.length
  · simp [h, Nat.min_eq_left h]
  · have : min r.lo.length bs.length ≠ r.lo.length := by omega
    simp [h, this]

/-- **Specification** of `CMap.codeLen` (the definition before task 13.39, scanning every
codespace range per length): the code length (1–4 when the CMap is sane) at the head of `bs`
(see the module doc). -/
def CMap.codeLenList (m : CMap) (bs : List UInt8) : Nat :=
  let exact := [1, 2, 3, 4].find? fun n =>
    m.codespace.any fun r => r.lo.length == n && r.matches bs
  match exact with
  | some n => n
  | none =>
    match m.codespace.map (·.lo.length) |>.min? with
    | some n => n
    | none =>
      match m.chars.head?, m.ranges.head? with
      | some (c, _), _ => c.length
      | none, some r => r.lo.length
      | none, none => 1

/-- The distinct ranges of length `n` (1–4) of a codespace index. -/
def CsIndex.bucket (x : CsIndex) : Nat → List CodeRange
  | 1 => x.b1
  | 2 => x.b2
  | 3 => x.b3
  | 4 => x.b4
  | _ => []

/-- Whether a codespace range of length `n` matches the head of `bs` (the bucket when the index
is usable, else the scan of `cs`). A bucket range is also checked to have length `n` (true of a
built index; task 13.69: so the answer depends only on the first `n` bytes, `has_take`). -/
def CsIndex.has (x : CsIndex) (cs : List CodeRange) (n : Nat) (bs : List UInt8) : Bool :=
  if x.ok then (x.bucket n).any fun r => r.lo.length == n && r.matchesF bs
  else cs.any fun r => r.lo.length == n && r.matches bs

/-- The shortest codespace length (stored when the index is usable). -/
def CsIndex.minLenOf (x : CsIndex) (cs : List CodeRange) : Option Nat :=
  if x.ok then x.minLen else cs.map (·.lo.length) |>.min?

/-- The code length at the head of `bs` (see the module doc), through the codespace index:
each length looks only at the distinct ranges of that length (task 13.39; equal to
`codeLenList` for an indexed CMap, `codeLen_eq_list`). -/
def CMap.codeLen (m : CMap) (bs : List UInt8) : Nat :=
  let exact := [1, 2, 3, 4].find? fun n => m.csIndex.has m.codespace n bs
  match exact with
  | some n => n
  | none =>
    match m.csIndex.minLenOf m.codespace with
    | some n => n
    | none =>
      match m.chars.head?, m.ranges.head? with
      | some (c, _), _ => c.length
      | none, some r => r.lo.length
      | none, none => 1

/-- Split a string into character codes (§9.7.6.2). -/
def CMap.codes (m : CMap) : List UInt8 → List (List UInt8)
  | [] => []
  | b :: bs =>
    let k := m.codeLen (b :: bs) - 1
    (b :: bs.take k) :: m.codes (bs.drop k)
termination_by l => l.length
decreasing_by simp; omega

/-- **Decoding consumes the input**: the codes concatenate to the input. -/
theorem CMap.codes_flatten (m : CMap) : ∀ bs : List UInt8, (m.codes bs).flatten = bs
  | [] => by simp [CMap.codes]
  | b :: bs => by
    rw [CMap.codes]
    simp only [List.flatten_cons, List.cons_append]
    rw [CMap.codes_flatten m (bs.drop _), List.take_append_drop]
termination_by bs => bs.length
decreasing_by simp; omega

/-- Every code is non-empty. -/
theorem CMap.codes_ne_nil (m : CMap) : ∀ bs : List UInt8, ∀ c ∈ m.codes bs, c ≠ []
  | [] => by simp [CMap.codes]
  | b :: bs => by
    rw [CMap.codes]
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with h | h
    · simp [h]
    · exact CMap.codes_ne_nil m _ c h
termination_by bs => bs.length
decreasing_by simp; omega

/-- The Unicode text of one `bfrange` for code `c` (same length as `lo`), if in range. -/
def BfRange.lookup (r : BfRange) (c : List UInt8) : Option String :=
  if c.length == r.lo.length && beValue r.lo ≤ beValue c && beValue c ≤ beValue r.hi then
    let off := beValue c - beValue r.lo
    match r.dst with
    | .base d => some (ofUtf16 (beBytes d.length (beValue d + off)))
    | .array ds => ds[off]?
  else none

/-- **Specification** of `CMap.lookup` (the definition before task 13.39): the Unicode text of a
code, `bfchar` (binary search), then the first matching `bfrange` in file order (a scan). -/
def CMap.lookupList (m : CMap) (c : List UInt8) : Option String :=
  let k := keyOf c
  match m.table.binSearch (k, "") (fun a b => a.1 < b.1) with
  | some (_, s) => some s
  | none => m.ranges.findSome? (·.lookup c)

/-- Whether grid cell `j` holds `v`: `g[j] ≤ v < g[j+1]` (or `j` is the last cell). -/
def cellOk (g : Array Nat) (j v : Nat) : Bool :=
  match g[j]?, g[j + 1]? with
  | some x, some y => x ≤ v && v < y
  | some x, none => x ≤ v
  | none, _ => false

/-- The text of the first range of `rs` (in file order) that maps `c`, through the index:
binary search for the grid cell of `c`'s key, then the least index on the cell's path in the
segment tree, `O(log n)` for `n` ranges. Falls back to the scan when the index is not usable or
the cell found does not check (`RangeIndex.find_build`: the scan, for every list). -/
def RangeIndex.find (x : RangeIndex) (rs : List BfRange) (c : List UInt8) : Option String :=
  if x.ok then
    if c.length ≤ 4 then
      let v := keyLV c.length (beValue c)
      match x.grid[0]? with
      | none => none
      | some g0 =>
        if v < g0 then none
        else
          let j := lastLEGo x.grid v 0 x.grid.size
          if cellOk x.grid j v then
            match x.tree.query 0 x.grid.size j with
            | some i => (x.arr[i]?).bind (·.lookup c)
            | none => none
          else rs.findSome? (·.lookup c)
    else none
  else rs.findSome? (·.lookup c)

/-- The Unicode text of a code: `bfchar` (binary search), then the first matching `bfrange`
through the range index (task 13.39; equal to `lookupList` for an indexed CMap,
`lookup_eq_list`). -/
def CMap.lookup (m : CMap) (c : List UInt8) : Option String :=
  let k := keyOf c
  match m.table.binSearch (k, "") (fun a b => a.1 < b.1) with
  | some (_, s) => some s
  | none => m.rindex.find m.ranges c

/-- Decode a shown string: its codes, each with its Unicode text when mapped. -/
def CMap.decode (m : CMap) (bs : List UInt8) : List (List UInt8 × Option String) :=
  (m.codes bs).map fun c => (c, m.lookup c)

/-- **Decoding consumes the input** (`decode` form). -/
theorem CMap.decode_flatten (m : CMap) (bs : List UInt8) :
    ((m.decode bs).map Prod.fst).flatten = bs := by
  simp [CMap.decode, List.map_map, Function.comp_def, CMap.codes_flatten]

/-! ## The indexes equal the list definitions (task 13.39)

`RangeIndex.find_build`: the range index answers every code as the scan `List.findSome?` of
the ranges in file order — the first range that maps the code wins, overlapping or not.
`CsIndex.has_build`: the codespace buckets answer as the scan. Hence `lookup_eq_list`,
`codeLen_eq_list`, `codes_eq_list`, `decode_eq_list` for every indexed CMap, and `parse_lookup`,
`parse_codeLen`, `parse_decode` for every parsed one. -/

/-! ### Least elements -/

/-- Lists with the same members have the same least element. -/
theorem min?_congr {l₁ l₂ : List Nat} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.min? = l₂.min? := by
  cases h₁ : l₁.min? with
  | none =>
    have e₁ : l₁ = [] := List.min?_eq_none_iff.1 h₁
    have e₂ : l₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have := (h x).2 hx; simp [e₁] at this
    simp [e₂]
  | some a =>
    obtain ⟨ha, hle⟩ := List.min?_eq_some_iff.1 h₁
    exact (List.min?_eq_some_iff.2 ⟨(h a).1 ha, fun b hb => hle b ((h b).2 hb)⟩).symm

/-- `omin` with nothing on the right. -/
theorem omin_none (a : Option Nat) : omin a none = a := by cases a <;> rfl

/-- `omin` of two least elements is the least element of the concatenation. -/
theorem omin_min? (l₁ l₂ : List Nat) : omin l₁.min? l₂.min? = (l₁ ++ l₂).min? := by
  cases h₁ : l₁.min? with
  | none => rw [List.min?_eq_none_iff.1 h₁]; simp [omin]
  | some a =>
    cases h₂ : l₂.min? with
    | none => rw [List.min?_eq_none_iff.1 h₂]; simp [omin, h₁]
    | some b =>
      obtain ⟨ha, hla⟩ := List.min?_eq_some_iff.1 h₁
      obtain ⟨hb, hlb⟩ := List.min?_eq_some_iff.1 h₂
      simp only [omin]
      refine (List.min?_eq_some_iff.2 ⟨?_, ?_⟩).symm
      · rcases Nat.le_total a b with h | h
        · rw [Nat.min_eq_left h]; exact List.mem_append_left _ ha
        · rw [Nat.min_eq_right h]; exact List.mem_append_right _ hb
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := hla x hx; omega
        · have := hlb x hx; omega

/-- Membership in the indices of a filtered interval list. -/
theorem mem_idx_filter {l : List (Nat × Nat × Nat)} {p : Nat × Nat × Nat → Bool} {i : Nat} :
    i ∈ (l.filter p).map (·.2.2) ↔ ∃ y ∈ l, p y = true ∧ y.2.2 = i := by
  simp only [List.mem_map, List.mem_filter, and_assoc]

/-! ### Segment tree -/

/-- At a node, the intervals covering cell `j` are the node's full ones and the partial ones
covering `j`. -/
theorem split_mem (lo hi j : Nat) (ivs : List (Nat × Nat × Nat)) (hlo : lo ≤ j) (hhi : j < hi)
    (i : Nat) :
    i ∈ (ivs.filter (fullAt lo hi)).map (·.2.2) ++
        ((ivs.filter (partAt lo hi)).filter (covers j)).map (·.2.2) ↔
      i ∈ (ivs.filter (covers j)).map (·.2.2) := by
  rw [List.mem_append, mem_idx_filter, mem_idx_filter, mem_idx_filter]
  constructor
  · rintro (⟨y, hy, hf, rfl⟩ | ⟨y, hy, hc, rfl⟩)
    · refine ⟨y, hy, ?_, rfl⟩
      simp only [fullAt, covers, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢; omega
    · exact ⟨y, (List.mem_filter.1 hy).1, hc, rfl⟩
  · rintro ⟨y, hy, hc, rfl⟩
    by_cases hf : fullAt lo hi y = true
    · exact Or.inl ⟨y, hy, hf, rfl⟩
    · refine Or.inr ⟨y, List.mem_filter.2 ⟨hy, ?_⟩, hc, rfl⟩
      simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [partAt, hf, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      omega

/-- **The segment tree answers the least index of the intervals covering a cell.** -/
theorem STree.build_query (lo hi : Nat) (ivs : List (Nat × Nat × Nat)) (j : Nat)
    (hlo : lo ≤ j) (hhi : j < hi) :
    (STree.build lo hi ivs).query lo hi j = ((ivs.filter (covers j)).map (·.2.2)).min? := by
  rw [STree.build]
  by_cases h : lo + 1 < hi
  · simp only [h, ↓reduceDIte]
    by_cases hp : (ivs.filter (partAt lo hi)).isEmpty = true
    · simp only [hp, ite_true, STree.query, omin_none, ite_self]
      apply min?_congr
      intro i
      rw [mem_idx_filter, mem_idx_filter]
      constructor
      · rintro ⟨y, hy, hf, rfl⟩
        refine ⟨y, hy, ?_, rfl⟩
        simp only [fullAt, covers, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢; omega
      · rintro ⟨y, hy, hc, rfl⟩
        refine ⟨y, hy, ?_, rfl⟩
        have hnp : ¬ partAt lo hi y = true := by
          rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hp
          exact hp y hy
        simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
        refine Classical.byContradiction fun hf => ?_
        apply hnp
        simp only [partAt, Bool.not_eq_true] at hf ⊢
        simp only [hf, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        omega
    · simp only [hp, Bool.false_eq_true, ite_false, STree.query]
      split
      · rw [STree.build_query lo ((lo + hi) / 2) _ j hlo (by omega), omin_min?]
        exact min?_congr (split_mem lo hi j ivs hlo hhi)
      · rw [STree.build_query ((lo + hi) / 2) hi _ j (by omega) hhi, omin_min?]
        exact min?_congr (split_mem lo hi j ivs hlo hhi)
  · simp only [h, ↓reduceDIte, STree.query, omin_none, ite_self]
    apply min?_congr
    intro i
    rw [mem_idx_filter, mem_idx_filter]
    constructor
    · rintro ⟨y, hy, hf, rfl⟩
      refine ⟨y, hy, ?_, rfl⟩
      simp only [fullAt, covers, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢; omega
    · rintro ⟨y, hy, hc, rfl⟩
      refine ⟨y, hy, ?_, rfl⟩
      simp only [fullAt, covers, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢; omega
termination_by hi - lo
decreasing_by all_goals omega

/-! ### Key intervals -/

/-- The members of `keyIvs`: the non-empty key intervals of the ranges, with their indices. -/
theorem mem_keyIvs (x : Nat × Nat × Nat) : ∀ (rs : List BfRange) (acc : List (Nat × Nat × Nat))
    (k : Nat), x ∈ keyIvs acc k rs ↔ x ∈ acc ∨
      ∃ i r, rs[i]? = some r ∧ r.keyIv.1 < r.keyIv.2 ∧ x = (r.keyIv.1, r.keyIv.2, i + k)
  | [], acc, k => by simp [keyIvs]
  | r :: rs, acc, k => by
    rw [keyIvs, mem_keyIvs x rs]
    constructor
    · rintro (h | ⟨i, r', hr', hlt, rfl⟩)
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · right; exact ⟨0, r, rfl, by assumption, by simp⟩
          · left; exact h
        · left; exact h
      · right
        exact ⟨i + 1, r', by simpa using hr', hlt, Prod.ext rfl (Prod.ext rfl (by simp; omega))⟩
    · rintro (h | ⟨i, r', hr', hlt, rfl⟩)
      · left; split <;> simp [h]
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
          subst hr'
          left; simp [hlt]
        | succ i =>
          right
          exact ⟨i, r', by simpa using hr', hlt, Prod.ext rfl (Prod.ext rfl (by simp; omega))⟩

/-- `beValue` from an accumulator `a`. -/
theorem foldl_be_lt (bs : List UInt8) :
    ∀ a, bs.foldl (fun a b => a * 256 + b.toNat) a < (a + 1) * 256 ^ bs.length := by
  induction bs with
  | nil => intro a; simp
  | cons b t ih =>
    intro a
    simp only [List.foldl_cons, List.length_cons]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have h1 := ih (a * 256 + b.toNat)
    have h2 : (a * 256 + b.toNat + 1) * 256 ^ t.length ≤ (a + 1) * 256 ^ (t.length + 1) := by
      rw [Nat.pow_succ]
      have : a * 256 + b.toNat + 1 ≤ (a + 1) * 256 := by omega
      calc (a * 256 + b.toNat + 1) * 256 ^ t.length ≤ (a + 1) * 256 * 256 ^ t.length :=
            Nat.mul_le_mul_right _ this
        _ = (a + 1) * (256 ^ t.length * 256) := by rw [Nat.mul_assoc, Nat.mul_comm 256]
    omega

/-- The value of a code of at most four bytes is below `codeBound`. -/
theorem beValue_lt_bound (bs : List UInt8) (h : bs.length ≤ 4) : beValue bs < codeBound := by
  have h1 := foldl_be_lt bs 0
  have h2 : 256 ^ bs.length ≤ 4294967296 := by
    have := Nat.pow_le_pow_right (n := 256) (by decide) h
    simpa using this
  simp only [Nat.zero_add, Nat.one_mul] at h1
  simp only [beValue, codeBound]
  omega

/-- An array lookup is defined below the size. -/
theorem isSome_getElem?_iff (ds : Array String) (i : Nat) : (ds[i]?).isSome = true ↔ i < ds.size := by
  by_cases h : i < ds.size
  · simp [h]
  · simp [h]

/-- A range maps only codes of its length. -/
theorem lookup_isSome_len {r : BfRange} {c : List UInt8} (h : (r.lookup c).isSome = true) :
    c.length = r.lo.length := by
  unfold BfRange.lookup at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact hc.1.1
  · simp at h

/-- **The codes a range maps are its key interval**: for codes and ranges of at most four
bytes, `BfRange.lookup` answers exactly on `[keyIv.1, keyIv.2)` (the array form only up to the
end of its array). -/
theorem lookup_isSome_iff (r : BfRange) (c : List UInt8) (hr : r.lo.length ≤ 4)
    (hc : c.length ≤ 4) :
    (r.lookup c).isSome = true ↔
      (r.keyIv.1 ≤ keyLV c.length (beValue c) ∧ keyLV c.length (beValue c) < r.keyIv.2) := by
  have hv := beValue_lt_bound c hc
  have hs := beValue_lt_bound r.lo hr
  simp only [BfRange.keyIv, BfRange.endV, keyLV, keyBlock, codeBound] at hv hs ⊢
  unfold BfRange.lookup
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    cases hd : r.dst with
    | base d => simp only [Option.isSome_some, true_iff]; omega
    | array ds =>
      simp only [isSome_getElem?_iff]
      omega
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    cases hd : r.dst with
    | base d => simp only []; omega
    | array ds => simp only []; omega

/-! ### First match -/

/-- No element maps: the scan finds nothing. -/
theorem findSome?_none_of {α β : Type} (l : List α) (f : α → Option β)
    (h : ∀ (i : Nat) (y : α), l[i]? = some y → f y = none) : l.findSome? f = none :=
  List.findSome?_eq_none_iff.2 fun x hx => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    exact h i x hi

/-- The first element that maps is the scan's answer. -/
theorem findSome?_of_first {α β : Type} : ∀ (l : List α) (f : α → Option β) (m : Nat) (y : α),
    l[m]? = some y → (f y).isSome = true →
    (∀ k < m, ∀ y', l[k]? = some y' → f y' = none) → l.findSome? f = f y
  | [], _, _, _, h, _, _ => by simp at h
  | a :: t, f, 0, y, h, hs, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    cases hfy : f a with
    | none => simp [hfy] at hs
    | some b => simp [hfy]
  | a :: t, f, m + 1, y, h, hs, hk => by
    have ha : f a = none := hk 0 (by omega) a rfl
    simp only [List.findSome?_cons, ha]
    exact findSome?_of_first t f m y (by simpa using h) hs fun k hk' y' hy' =>
      hk (k + 1) (by omega) y' (by simpa using hy')

/-! ### Grid -/

/-- A sorted list (`monoL`) is pairwise ordered. -/
theorem monoL_pairwise : ∀ l : List Nat, monoL l = true → l.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [monoL, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := monoL_pairwise (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact Nat.le_trans h.1 ((List.pairwise_cons.1 ih).1 x hx)

/-- Cells of a sorted grid are ordered by position. -/
theorem mono_le {g : Array Nat} (hm : monoL g.toList = true) {i j a b : Nat} (hij : i ≤ j)
    (ha : g[i]? = some a) (hb : g[j]? = some b) : a ≤ b := by
  rcases Nat.lt_or_eq_of_le hij with hlt | rfl
  · rw [← Array.getElem?_toList] at ha hb
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hb
    exact List.pairwise_iff_getElem.1 (monoL_pairwise _ hm) i j hi' hj' hlt
  · rw [ha] at hb; cases hb; exact Nat.le_refl _

/-- A defined cell is inside the grid. -/
theorem get_lt {g : Array Nat} {k a : Nat} (h : g[k]? = some a) : k < g.size := by
  refine Classical.byContradiction fun hc => ?_
  rw [Array.getElem?_eq_none (by omega)] at h
  cases h

/-- What `cellOk` checks. -/
theorem cellOk_spec {g : Array Nat} {j v : Nat} (h : cellOk g j v = true) :
    ∃ x, g[j]? = some x ∧ x ≤ v ∧ ∀ y, g[j + 1]? = some y → v < y := by
  unfold cellOk at h
  split at h
  · rename_i x y hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨x, hx, h.1, fun y' hy' => by rw [hy] at hy'; cases hy'; exact h.2⟩
  · rename_i x hx hy
    simp only [decide_eq_true_eq] at h
    exact ⟨x, hx, h, fun y' hy' => by rw [hy] at hy'; cases hy'⟩
  · simp at h

/-- **Grid cells stand for keys**: when `v` lies in cell `j` of a sorted grid, an interval whose
bounds are grid points `g[p] = s`, `g[q] = e` covers cell `j` exactly when `s ≤ v < e`. -/
theorem cell_covers {g : Array Nat} (hm : monoL g.toList = true) {j v x : Nat}
    (hx : g[j]? = some x) (hxv : x ≤ v) (hy : ∀ y, g[j + 1]? = some y → v < y)
    {p q s e : Nat} (hp : g[p]? = some s) (hq : g[q]? = some e) :
    (p ≤ j ∧ j < q) ↔ (s ≤ v ∧ v < e) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Nat.le_trans (mono_le hm h1 hp hx) hxv, ?_⟩
    have hq' := get_lt hq
    have h3 : g[j + 1]? = some g[j + 1] := Array.getElem?_eq_getElem (by omega)
    exact Nat.lt_of_lt_of_le (hy _ h3) (mono_le hm (by omega) h3 hq)
  · rintro ⟨h1, h2⟩
    constructor
    · refine Classical.byContradiction fun hc => ?_
      have hp' := get_lt hp
      have h3 : g[j + 1]? = some g[j + 1] := Array.getElem?_eq_getElem (by omega)
      have := hy _ h3
      have := mono_le hm (by omega : j + 1 ≤ p) h3 hp
      omega
    · refine Classical.byContradiction fun hc => ?_
      have := mono_le hm (by omega : q ≤ j) hq hx
      omega

/-! ### The range index -/

/-- **The range index is the scan**: for every list of ranges and every code, `find` on the
index built from the list returns what `List.findSome?` returns on the list — the text of the
first range in file order that maps the code (overlapping ranges included: the segment tree
returns the least index among the ranges covering the code's cell, and the array form's
`keyIv` stops at the end of its array, where `findSome?` moves on to the next range). -/
theorem RangeIndex.find_build (rs : List BfRange) (c : List UInt8) :
    (RangeIndex.build rs).find rs c = rs.findSome? (·.lookup c) := by
  have hmem : ∀ x, x ∈ keyIvs [] 0 rs ↔ ∃ i r, rs[i]? = some r ∧ r.keyIv.1 < r.keyIv.2 ∧
      x = (r.keyIv.1, r.keyIv.2, i) := by
    intro x; rw [mem_keyIvs]; simp
  unfold RangeIndex.find RangeIndex.build
  simp only []
  generalize keyIvs [] 0 rs = ivs at hmem ⊢
  generalize gridOf ivs = g
  split
  · rename_i hok
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨hlen, hm⟩, hiv⟩ := hok
    have hlen' : ∀ (i : Nat) (r : BfRange), rs[i]? = some r → r.lo.length ≤ 4 := fun i r h =>
      hlen r (List.mem_of_getElem? h)
    -- a range that maps `c` has its interval in `ivs`
    have hin : c.length ≤ 4 → ∀ i r, rs[i]? = some r → (r.lookup c).isSome = true →
        (r.keyIv.1, r.keyIv.2, i) ∈ ivs ∧ r.keyIv.1 ≤ keyLV c.length (beValue c) ∧
          keyLV c.length (beValue c) < r.keyIv.2 := by
      intro hc i r hr hs
      have hk := (lookup_isSome_iff r c (hlen' i r hr) hc).1 hs
      exact ⟨(hmem _).2 ⟨i, r, hr, by omega, rfl⟩, hk⟩
    split
    · rename_i hc
      generalize hv : keyLV c.length (beValue c) = v at hin
      split
      · rename_i h0
        symm
        apply findSome?_none_of
        intro i r hr
        cases hs : (r.lookup c) with
        | none => rfl
        | some t =>
          have hx := (hin hc i r hr (by simp [hs])).1
          have := get_lt (hiv _ hx).1
          rw [Array.getElem?_eq_getElem (by omega)] at h0
          cases h0
      · rename_i g0 h0
        split
        · rename_i hlt
          symm
          apply findSome?_none_of
          intro i r hr
          cases hs : (r.lookup c) with
          | none => rfl
          | some t =>
            obtain ⟨hx, hle, _⟩ := hin hc i r hr (by simp [hs])
            have := mono_le hm (Nat.zero_le _) h0 (hiv _ hx).1
            omega
        · split
          · rename_i hcell
            obtain ⟨x, hx, hxv, hy⟩ := cellOk_spec hcell
            generalize lastLEGo g v 0 g.size = j at hx hy
            rw [STree.build_query 0 g.size _ j (Nat.zero_le _) (get_lt hx)]
            have hA : ∀ i, i ∈ (((ivs.map fun x => (lastLEGo g x.1 0 g.size,
                lastLEGo g x.2.1 0 g.size, x.2.2)).filter (covers j)).map (·.2.2)) ↔
                ∃ r, rs[i]? = some r ∧ (r.lookup c).isSome = true := by
              intro i
              rw [mem_idx_filter]
              constructor
              · rintro ⟨y, hy', hcov, rfl⟩
                obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy'
                obtain ⟨hp, hq⟩ := hiv z hz
                simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hcov
                have hk := (cell_covers hm hx hxv hy hp hq).1 hcov
                obtain ⟨i', r, hr, _, rfl⟩ := (hmem z).1 hz
                exact ⟨r, hr, (lookup_isSome_iff r c (hlen' i' r hr) hc).2 (hv ▸ hk)⟩
              · rintro ⟨r, hr, hs⟩
                obtain ⟨hz, hk⟩ := hin hc i r hr hs
                refine ⟨_, List.mem_map.2 ⟨_, hz, rfl⟩, ?_, rfl⟩
                obtain ⟨hp, hq⟩ := hiv _ hz
                simp only [covers, Bool.and_eq_true, decide_eq_true_eq]
                exact (cell_covers hm hx hxv hy hp hq).2 (hv ▸ hk)
            split
            · rename_i m hmin
              obtain ⟨hmm, hle⟩ := List.min?_eq_some_iff.1 hmin
              obtain ⟨r, hr, hs⟩ := (hA m).1 hmm
              rw [List.getElem?_toArray, hr, Option.bind_some]
              symm
              refine findSome?_of_first rs _ m r hr hs fun k hk r' hr' => ?_
              cases hs' : r'.lookup c with
              | none => rfl
              | some t =>
                have := hle k ((hA k).2 ⟨r', hr', by simp [hs']⟩)
                omega
            · rename_i hmin
              have he := List.min?_eq_none_iff.1 hmin
              symm
              apply findSome?_none_of
              intro i r hr
              cases hs : (r.lookup c) with
              | none => rfl
              | some t =>
                have := (hA i).2 ⟨r, hr, by simp [hs]⟩
                rw [he] at this
                cases this
          · rfl
    · rename_i hc
      symm
      apply findSome?_none_of
      intro i r hr
      cases hs : (r.lookup c) with
      | none => rfl
      | some t =>
        have := lookup_isSome_len (r := r) (c := c) (by simp [hs])
        have := hlen' i r hr
        omega
  · rfl

/-- **`lookup` is the list definition** for a CMap whose range index is built from its ranges
(every parsed CMap, `parse_lookup`). -/
theorem CMap.lookup_eq_list (m : CMap) (h : m.rindex = RangeIndex.build m.ranges)
    (c : List UInt8) : m.lookup c = m.lookupList c := by
  unfold CMap.lookup CMap.lookupList
  rw [h, RangeIndex.find_build]

/-! ### The `bfchar` table: the last entry per code wins (task 13.48) -/

/-- **Specification** of a `bfchar` lookup (Decisions, task 13.48): when a code is mapped more
than once, the last entry in file order wins. -/
def lastChar (chars : List (List UInt8 × String)) (c : List UInt8) : Option String :=
  (chars.reverse.find? (·.1 == c)).map (·.2)

/-- **Specification** of `CMap.lookup`: the last `bfchar` entry of the code, else the first
`bfrange` in file order that maps it (`lookup_eq_spec`, `parse_lookup_spec`). -/
def CMap.lookupSpec (m : CMap) (c : List UInt8) : Option String :=
  (lastChar m.chars c).or (m.ranges.findSome? (·.lookup c))

/-- The last entry of a key in a list, as found by the table (keys instead of codes). -/
def lastKey (chars : List (List UInt8 × String)) (k : Nat) : Option String :=
  (chars.reverse.find? (fun e => keyOf e.1 == k)).map (·.2)

/-- The key fold never decreases its accumulator. -/
theorem foldl_key_ge (bs : List UInt8) :
    ∀ a : Nat, a ≤ bs.foldl (fun a b => a * 256 + b.toNat) a := by
  induction bs with
  | nil => intro a; simp
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

/-- Every key is positive. -/
theorem keyOf_pos (bs : List UInt8) : 1 ≤ keyOf bs := foldl_key_ge bs 1

/-- The key of a code with one more byte. -/
theorem keyOf_append (bs : List UInt8) (b : UInt8) :
    keyOf (bs ++ [b]) = keyOf bs * 256 + b.toNat := by
  simp [keyOf, List.foldl_append]

/-- `keyOf` is injective (bounded by total length, for the induction). -/
theorem keyOf_inj_aux : ∀ (n : Nat) (a b : List UInt8), a.length + b.length ≤ n →
    keyOf a = keyOf b → a = b := by
  intro n
  induction n with
  | zero => intro a b h _; cases a <;> cases b <;> simp_all
  | succ n ih =>
    intro a b hl h
    have h0 : keyOf [] = 1 := rfl
    rcases List.eq_nil_or_concat a with ha | ⟨a', x, ha⟩ <;>
      rcases List.eq_nil_or_concat b with hb | ⟨b', y, hb⟩ <;>
      try simp only [List.concat_eq_append] at *
    · rw [ha, hb]
    · subst ha hb
      rw [keyOf_append] at h
      have := keyOf_pos b'
      omega
    · subst ha hb
      rw [keyOf_append] at h
      have := keyOf_pos a'
      omega
    · subst ha hb
      rw [keyOf_append, keyOf_append] at h
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      have h1 : keyOf a' = keyOf b' := by omega
      have h2 : x.toNat = y.toNat := by omega
      have : a' = b' := ih a' b' (by simp at hl; omega) h1
      rw [this, UInt8.toNat_inj.mp h2]

/-- **`keyOf` is injective**: distinct codes (of any lengths) have distinct keys. -/
theorem keyOf_inj {a b : List UInt8} (h : keyOf a = keyOf b) : a = b :=
  keyOf_inj_aux _ a b (Nat.le_refl _) h

/-- What `Array.binSearchAux` finds (by key) is an element with the key sought. -/
theorem binSearchAux_sound {β : Type} (as : Array (Nat × β)) (k : Nat × β) (a : Nat × β) :
    ∀ (n : Nat) (lo : Fin (as.size + 1)) (hi : Fin as.size) (h : lo.1 ≤ hi.1), hi.1 - lo.1 < n →
      Array.binSearchAux (fun a b => decide (a.1 < b.1)) id as k lo hi h = some a →
      a ∈ as ∧ a.1 = k.1 := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro lo hi h hn hr
    unfold Array.binSearchAux at hr
    simp only at hr
    split at hr
    · split at hr
      · exact ih _ _ _ (by simp; omega) hr
      · simp at hr
    · split at hr
      · split at hr
        · simp at hr
        · exact ih _ _ _ (by simp; omega) hr
      · simp only [id, Option.some.injEq] at hr
        subst hr
        refine ⟨Array.getElem_mem _, ?_⟩
        simp_all only [decide_eq_true_eq]
        omega

/-- `Array.binSearchAux` (by key) on an array sorted by key finds something when an element
with the key sought lies between `lo` and `hi`. -/
theorem binSearchAux_complete {β : Type} (as : Array (Nat × β)) (k : Nat × β)
    (hm : ∀ (i j : Nat) (hi : i < as.size) (hj : j < as.size), i ≤ j → as[i].1 ≤ as[j].1)
    (i : Nat) (hi : i < as.size) (hk : as[i].1 = k.1) :
    ∀ (n : Nat) (lo : Fin (as.size + 1)) (hi' : Fin as.size) (h : lo.1 ≤ hi'.1),
      hi'.1 - lo.1 < n → lo.1 ≤ i → i ≤ hi'.1 →
      (Array.binSearchAux (fun a b => decide (a.1 < b.1)) id as k lo hi' h).isSome := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro lo hi' h hn hlo hhi
    unfold Array.binSearchAux
    simp only
    have hmid : (lo.1 + hi'.1) / 2 < as.size := by omega
    split
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      have him : (lo.1 + hi'.1) / 2 < i := by
        refine Nat.lt_of_not_le fun hle => ?_
        have := hm i _ hi hmid hle
        omega
      split
      · exact ih _ _ _ (by simp; omega) (by simp; omega) hhi
      · omega
    · split
      · rename_i hgt
        simp only [decide_eq_true_eq] at hgt
        have him : i < (lo.1 + hi'.1) / 2 := by
          refine Nat.lt_of_not_le fun hle => ?_
          have := hm _ i hmid hi hle
          omega
        split
        · omega
        · exact ih _ _ _ (by simp; omega) hlo (by simp; omega)
      · simp

/-- What `Array.binSearch` finds (by key) is an element with the key sought. -/
theorem binSearch_some {β : Type} (as : Array (Nat × β)) (k : Nat × β) (a : Nat × β)
    (h : as.binSearch k (fun a b => decide (a.1 < b.1)) = some a) : a ∈ as ∧ a.1 = k.1 := by
  unfold Array.binSearch at h
  simp only [ite_self] at h
  split at h
  · split at h
    · exact binSearchAux_sound as k a _ _ _ _ (Nat.lt_succ_self _) h
    · simp at h
  · simp at h

/-- `Array.binSearch` (by key) on an array sorted by key finds something when the array holds
an element with the key sought. -/
theorem binSearch_isSome {β : Type} (as : Array (Nat × β)) (k : Nat × β)
    (hs : as.toList.Pairwise (fun a b => a.1 ≤ b.1)) (a : Nat × β) (ha : a ∈ as)
    (hk : a.1 = k.1) : (as.binSearch k (fun a b => decide (a.1 < b.1))).isSome := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ha
  have hm : ∀ (i j : Nat) (hi : i < as.size) (hj : j < as.size), i ≤ j → as[i].1 ≤ as[j].1 := by
    intro i j hi hj hij
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · have := List.pairwise_iff_getElem.mp hs i j (by simpa using hi) (by simpa using hj) hlt
      simpa using this
    · exact Nat.le_refl _
  unfold Array.binSearch
  simp only [ite_self]
  split
  · split
    · exact binSearchAux_complete as k hm i hi hk _ _ _ _ (Nat.lt_succ_self _) (Nat.zero_le _)
        (by simp only; omega)
    · omega
  · omega

/-- Inserting the entries in order into an ordered map: a key maps to its last entry, else to
what the map held. -/
theorem getElem?_foldl_insert (k : Nat) :
    ∀ (chars : List (List UInt8 × String)) (t : Std.TreeMap Nat String compare),
      (chars.foldl (fun t e => t.insert (keyOf e.1) e.2) t)[k]? = (lastKey chars k).or t[k]? := by
  intro chars
  induction chars with
  | nil => intro t; simp [lastKey]
  | cons x xs ih =>
    intro t
    rw [List.foldl_cons, ih, Std.TreeMap.getElem?_insert]
    simp only [lastKey, List.reverse_cons, List.find?_append, List.find?_singleton]
    by_cases hx : keyOf x.1 = k
    · simp only [hx, Std.compare_self, ↓reduceIte, beq_self_eq_true]
      cases xs.reverse.find? (fun e => keyOf e.1 == k) <;> simp
    · have : ¬ compare (keyOf x.1) k = .eq := by
        rw [Nat.compare_eq_eq]; exact hx
      simp only [this, ↓reduceIte, beq_iff_eq, hx]
      cases xs.reverse.find? (fun e => keyOf e.1 == k) <;> simp

/-- The members of the table: each key with the text of its last entry. -/
theorem mem_buildTable (chars : List (List UInt8 × String)) (k : Nat) (v : String) :
    (k, v) ∈ buildTable chars ↔ lastKey chars k = some v := by
  unfold buildTable
  rw [Std.TreeMap.mem_toArray_iff_getElem?_eq_some, getElem?_foldl_insert]
  simp

/-- The table is sorted by key (strictly: one entry per key). -/
theorem buildTable_sorted (chars : List (List UInt8 × String)) :
    (buildTable chars).toList.Pairwise (fun a b => a.1 < b.1) := by
  unfold buildTable
  rw [Std.TreeMap.toList_toArray]
  exact (Std.TreeMap.ordered_keys_toList).imp fun h => by
    rw [Nat.compare_eq_lt] at h; exact h

/-- Looking up a code's key is looking up the code (`keyOf_inj`). -/
theorem lastKey_keyOf (chars : List (List UInt8 × String)) (c : List UInt8) :
    lastKey chars (keyOf c) = lastChar chars c := by
  have hk : ∀ e : List UInt8 × String, (keyOf e.1 == keyOf c) = (e.1 == c) := fun e => by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact ⟨keyOf_inj, fun h => h ▸ rfl⟩
  simp only [lastKey, lastChar, hk]

/-- **The table lookup is "the last entry wins"**: the binary search of `lookup`/`lookupList`
in `buildTable chars` finds exactly the text of the last entry of the code in file order. -/
theorem binSearch_buildTable (chars : List (List UInt8 × String)) (c : List UInt8) :
    ((buildTable chars).binSearch (keyOf c, "") (fun a b => decide (a.1 < b.1))).map (·.2) =
      lastChar chars c := by
  rw [← lastKey_keyOf]
  cases hs : lastKey chars (keyOf c) with
  | none =>
    cases hb : (buildTable chars).binSearch (keyOf c, "") (fun a b => decide (a.1 < b.1)) with
    | none => rfl
    | some a =>
      obtain ⟨ha, hk⟩ := binSearch_some _ _ _ hb
      have : (a.1, a.2) ∈ buildTable chars := ha
      rw [mem_buildTable, hk] at this
      simp [hs] at this
  | some v =>
    have hm : (keyOf c, v) ∈ buildTable chars := (mem_buildTable _ _ _).mpr hs
    have hsort := (buildTable_sorted chars).imp fun h => Nat.le_of_lt h
    have hi := binSearch_isSome _ (keyOf c, "") hsort _ hm rfl
    cases hb : (buildTable chars).binSearch (keyOf c, "") (fun a b => decide (a.1 < b.1)) with
    | none => rw [hb] at hi; simp at hi
    | some a =>
      obtain ⟨ha, hk⟩ := binSearch_some _ _ _ hb
      have : (a.1, a.2) ∈ buildTable chars := ha
      rw [mem_buildTable, hk, hs] at this
      simp at this
      simp [this]

/-- **`lookupList` is "the last `bfchar` wins, then the first range"** for a CMap whose table is
built from its `bfchar` entries (every parsed CMap, `parse_table`). -/
theorem CMap.lookupList_eq_spec (m : CMap) (h : m.table = buildTable m.chars) (c : List UInt8) :
    m.lookupList c = m.lookupSpec c := by
  have hb := binSearch_buildTable m.chars c
  rw [← h] at hb
  unfold CMap.lookupList CMap.lookupSpec
  simp only
  cases hs : m.table.binSearch (keyOf c, "") (fun a b => decide (a.1 < b.1)) with
  | none => rw [hs] at hb; simp only [Option.map_none] at hb; rw [← hb]; rfl
  | some a => rw [hs] at hb; simp only [Option.map_some] at hb; rw [← hb]; rfl

/-- **`lookup` is "the last `bfchar` wins, then the first range"** for an indexed CMap whose
table is built from its `bfchar` entries. -/
theorem CMap.lookup_eq_spec (m : CMap) (h : m.Indexed) (ht : m.table = buildTable m.chars)
    (c : List UInt8) : m.lookup c = m.lookupSpec c := by
  rw [m.lookup_eq_list h.1, m.lookupList_eq_spec ht]

/-! ### The codespace index -/

/-- The members of `dedupCR`: those of the accumulator and of the list. -/
theorem mem_dedupCR (x : CodeRange) : ∀ (l acc : List CodeRange) (p : Option CodeRange),
    (∀ q, p = some q → q ∈ acc) → (x ∈ dedupCR p acc l ↔ x ∈ acc ∨ x ∈ l)
  | [], acc, p, _ => by simp [dedupCR]
  | r :: t, acc, p, hp => by
    unfold dedupCR
    split
    · rename_i h
      have hr : r ∈ acc := hp r (by simpa using h)
      rw [mem_dedupCR x t acc p hp]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl hr
          · exact Or.inr h
    · rw [mem_dedupCR x t (r :: acc) (some r) (fun q hq => by cases hq; simp)]
      simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h

/-- A bucket answers `any` as the scan of the ranges of its length. -/
theorem any_bucketOf (cs : List CodeRange) (n : Nat) (f : CodeRange → Bool) :
    (CsIndex.bucketOf cs n).any f = cs.any fun r => r.lo.length == n && f r := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, CsIndex.bucketOf]
  constructor
  · rintro ⟨x, hx, hf⟩
    rw [mem_dedupCR x _ [] none (by simp)] at hx
    simp only [List.not_mem_nil, false_or] at hx
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter] at hx
    exact ⟨x, hx.1, by simp only [hx.2, hf, Bool.and_self]⟩
  · rintro ⟨x, hx, hf⟩
    simp only [Bool.and_eq_true] at hf
    refine ⟨x, ?_, hf.2⟩
    rw [mem_dedupCR x _ [] none (by simp), (List.mergeSort_perm _ _).mem_iff, List.mem_filter]
    exact Or.inr ⟨hx, hf.1⟩

/-- **The codespace index is the scan** for each code length 1–4. -/
theorem CsIndex.has_build (cs : List CodeRange) (n : Nat) (hn : n ∈ [1, 2, 3, 4])
    (bs : List UInt8) :
    (CsIndex.build cs).has cs n bs = cs.any fun r => r.lo.length == n && r.matches bs := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [CsIndex.has, CsIndex.build, CsIndex.bucket, ite_true, any_bucketOf,
      CodeRange.matchesF_eq, ← Bool.and_assoc, Bool.and_self]

/-- `find?` with predicates that agree on the list. -/
theorem find?_congr' {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.find?_cons, h a (by simp)]
    rw [find?_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **`codeLen` is the list definition** for a CMap whose codespace index is built from its
codespace. -/
theorem CMap.codeLen_eq_list (m : CMap) (h : m.csIndex = CsIndex.build m.codespace)
    (bs : List UInt8) : m.codeLen bs = m.codeLenList bs := by
  unfold CMap.codeLen CMap.codeLenList
  rw [find?_congr' (q := fun n => m.codespace.any fun r => r.lo.length == n && r.matches bs)
    (fun n hn => by rw [h]; exact CsIndex.has_build _ n hn bs)]
  have : m.csIndex.minLenOf m.codespace = (m.codespace.map (·.lo.length)).min? := by
    rw [h]; simp [CsIndex.minLenOf, CsIndex.build]
  rw [this]

/-- **Specification** of `CMap.codes`: the split with `codeLenList`. -/
def CMap.codesList (m : CMap) : List UInt8 → List (List UInt8)
  | [] => []
  | b :: bs =>
    let k := m.codeLenList (b :: bs) - 1
    (b :: bs.take k) :: m.codesList (bs.drop k)
termination_by l => l.length
decreasing_by simp; omega

/-- **`codes` is the list definition** for an indexed codespace. -/
theorem CMap.codes_eq_list (m : CMap) (h : m.csIndex = CsIndex.build m.codespace) :
    ∀ bs : List UInt8, m.codes bs = m.codesList bs
  | [] => by simp [CMap.codes, CMap.codesList]
  | b :: bs => by
    rw [CMap.codes, CMap.codesList, CMap.codeLen_eq_list m h, CMap.codes_eq_list m h (bs.drop _)]
termination_by bs => bs.length
decreasing_by simp; omega

/-- **Specification** of `CMap.decode`: the list definitions of `codes` and `lookup`. -/
def CMap.decodeList (m : CMap) (bs : List UInt8) : List (List UInt8 × Option String) :=
  (m.codesList bs).map fun c => (c, m.lookupList c)

/-- **`decode` is the list definition** for an indexed CMap. -/
theorem CMap.decode_eq_list (m : CMap) (h : m.Indexed) (bs : List UInt8) :
    m.decode bs = m.decodeList bs := by
  simp only [CMap.decode, CMap.decodeList, CMap.codes_eq_list m h.2, CMap.lookup_eq_list m h.1]

/-- **Parsed CMaps look up as the list definition.** -/
theorem parse_lookup (bytes : ByteArray) (c : List UInt8) :
    (parse bytes).lookup c = (parse bytes).lookupList c :=
  (parse bytes).lookup_eq_list (parse_indexed bytes).1 c

/-- Every parsed CMap's `bfchar` table is built from its `bfchar` entries. -/
theorem parse_table (bytes : ByteArray) : (parse bytes).table = buildTable (parse bytes).chars :=
  rfl

/-- **Parsed CMaps look up as "the last `bfchar` wins, then the first range"** (Decisions,
task 13.48). -/
theorem parse_lookup_spec (bytes : ByteArray) (c : List UInt8) :
    (parse bytes).lookup c = (parse bytes).lookupSpec c :=
  (parse bytes).lookup_eq_spec (parse_indexed bytes) (parse_table bytes) c

/-- **Parsed CMaps split codes as the list definition.** -/
theorem parse_codeLen (bytes : ByteArray) (bs : List UInt8) :
    (parse bytes).codeLen bs = (parse bytes).codeLenList bs :=
  (parse bytes).codeLen_eq_list (parse_indexed bytes).2 bs

/-- **Parsed CMaps decode as the list definition.** -/
theorem parse_decode (bytes : ByteArray) (bs : List UInt8) :
    (parse bytes).decode bs = (parse bytes).decodeList bs :=
  (parse bytes).decode_eq_list (parse_indexed bytes) bs

/-! ## Splitting a packed string (task 13.69)

`CMap.codesOf m a` is `m.codes (byteList a)`. The compiler runs `codesOfImpl`
(`codesOf_eq_impl`): the code length is read from a window of at most four bytes of the array
(`codeLen_take`), each code is built from the array (`sliceList`), and the codes are consed
onto an accumulator reversed once at the end, so no byte list of the string is made and the loop
runs in constant stack. `CMap.stepAt` and `CMap.codes_drop` are the step the loops (here and
`Text.advCMap`) are proved with. -/

/-- A codespace range of at most four bytes matches as on the first four bytes. -/
theorem CodeRange.matches_take (r : CodeRange) (bs : List UInt8) (h : r.lo.length ≤ 4) :
    r.matches (bs.take 4) = r.matches bs := by
  unfold CodeRange.matches
  dsimp only
  rw [List.take_take, Nat.min_eq_left h, List.length_take]
  congr 1
  simp only [decide_eq_decide]
  omega

/-- `matchesF` of a range of at most four bytes reads only the first four bytes. -/
theorem CodeRange.matchesF_take (r : CodeRange) (bs : List UInt8) (h : r.lo.length ≤ 4) :
    r.matchesF (bs.take 4) = r.matchesF bs := by
  unfold CodeRange.matchesF
  dsimp only
  rw [List.take_take, Nat.min_eq_left h]

/-- `CsIndex.has` for a length of at most four reads only the first four bytes. -/
theorem CsIndex.has_take (x : CsIndex) (cs : List CodeRange) (n : Nat) (hn : n ≤ 4)
    (bs : List UInt8) : x.has cs n (bs.take 4) = x.has cs n bs := by
  have k1 : ∀ r : CodeRange, (r.lo.length == n && r.matchesF (bs.take 4)) =
      (r.lo.length == n && r.matchesF bs) := by
    intro r
    by_cases hr : r.lo.length = n
    · rw [CodeRange.matchesF_take r bs (by omega)]
    · simp only [show (r.lo.length == n) = false from by simpa using hr, Bool.false_and]
  have k2 : ∀ r : CodeRange, (r.lo.length == n && r.matches (bs.take 4)) =
      (r.lo.length == n && r.matches bs) := by
    intro r
    by_cases hr : r.lo.length = n
    · rw [CodeRange.matches_take r bs (by omega)]
    · simp only [show (r.lo.length == n) = false from by simpa using hr, Bool.false_and]
  unfold CsIndex.has
  simp only [k1, k2]

/-- **The code length depends only on the first four bytes** (task 13.69). -/
theorem CMap.codeLen_take (m : CMap) (bs : List UInt8) :
    m.codeLen (bs.take 4) = m.codeLen bs := by
  unfold CMap.codeLen
  rw [find?_congr' (q := fun n => m.csIndex.has m.codespace n bs)
    (fun n hn => CsIndex.has_take _ _ n (by simp at hn; omega) bs)]

/-- The bytes `a[i], …, a[i+n-1]` (fewer at the end of the array), built from the array. -/
def sliceList (a : ByteArray) (i : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => if h : i < a.size then a[i] :: sliceList a (i + 1) n else []

/-- `sliceList` is a window of the byte list. -/
theorem sliceList_eq (a : ByteArray) :
    ∀ (i n : Nat), sliceList a i n = ((byteList a).drop i).take n
  | _, 0 => by simp [sliceList]
  | i, n + 1 => by
    unfold sliceList
    split
    · rename_i h
      rw [sliceList_eq a (i + 1) n, byteList_drop a i h]
      simp
    · rw [List.drop_of_length_le (by simp; omega)]
      simp

/-- The length of the code at byte `i` of `a`, at least 1 (as `CMap.codes` steps). -/
def CMap.stepAt (m : CMap) (a : ByteArray) (i : Nat) : Nat :=
  m.codeLen (sliceList a i 4) - 1 + 1

/-- **One step of `CMap.codes`** on the bytes from index `i`, read from the array. -/
theorem CMap.codes_drop (m : CMap) (a : ByteArray) (i : Nat) (h : i < a.size) :
    m.codes ((byteList a).drop i) =
      sliceList a i (m.stepAt a i) :: m.codes ((byteList a).drop (i + m.stepAt a i)) := by
  have hl := byteList_drop a i h
  have hk : m.codeLen (sliceList a i 4) = m.codeLen (a[i] :: (byteList a).drop (i + 1)) := by
    rw [sliceList_eq, hl, CMap.codeLen_take]
  have hd : (byteList a).drop (i + m.stepAt a i) =
      ((byteList a).drop (i + 1)).drop (m.stepAt a i - 1) := by
    rw [List.drop_drop]
    congr 1
    simp only [CMap.stepAt]
    omega
  rw [hd, sliceList_eq, hl, CMap.codes]
  simp only [CMap.stepAt, hk, Nat.add_sub_cancel, List.take_succ_cons]

/-- The codes of `a` from byte `i` on, consed in reverse onto `acc` and reversed at the end. -/
def CMap.codesGo (m : CMap) (a : ByteArray) (i : Nat) (acc : List (List UInt8)) :
    List (List UInt8) :=
  if _h : i < a.size then m.codesGo a (i + m.stepAt a i) (sliceList a i (m.stepAt a i) :: acc)
  else acc.reverse
termination_by a.size - i
decreasing_by simp only [CMap.stepAt]; omega

/-- `codesGo` is `acc.reverse` followed by the codes of the bytes from `i` on. -/
theorem CMap.codesGo_eq (m : CMap) (a : ByteArray) (i : Nat) (acc : List (List UInt8)) :
    m.codesGo a i acc = acc.reverse ++ m.codes ((byteList a).drop i) := by
  fun_induction m.codesGo a i acc with
  | case1 i acc h ih => rw [ih, m.codes_drop a i h]; simp
  | case2 i acc _ =>
    rw [List.drop_of_length_le (by simp; omega)]
    simp [CMap.codes]

/-- The codes of a packed shown string: `m.codes (byteList a)`. Compiled as `codesOfImpl`. -/
def CMap.codesOf (m : CMap) (a : ByteArray) : List (List UInt8) := m.codes (byteList a)

/-- `CMap.codesOf` without the byte list (`codesGo`). -/
def CMap.codesOfImpl (m : CMap) (a : ByteArray) : List (List UInt8) := m.codesGo a 0 []

/-- **The compiler runs `codesOfImpl` for `codesOf`** (task 13.69). -/
@[csimp] theorem CMap.codesOf_eq_impl : @CMap.codesOf = @CMap.codesOfImpl := by
  funext m a
  simp [CMap.codesOf, CMap.codesOfImpl, CMap.codesGo_eq]

/-! ## Spot checks -/

section Tests

private def b (s : String) : ByteArray := s.toUTF8

private def sample : CMap := parse (b "/CIDInit /ProcSet findresource begin
12 dict begin
begincmap
/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def
/CMapName /Adobe-Identity-UCS def
/CMapType 2 def
1 begincodespacerange
<0000> <FFFF>
endcodespacerange
3 beginbfchar
<0003> <0020>
<0011> <FB01>
<0012> <D835DC00>
endbfchar
2 beginbfrange
<0024> <0026> <0041>
<0030> <0032> [<0066006C> <0078> /eacute]
endbfrange
endcmap
CMapName currentdict /CMap defineresource pop
end
end")

#guard sample.codespace == [⟨[0, 0], [255, 255]⟩]
#guard sample.chars.length == 3 && sample.ranges.length == 2 && sample.entries == 6
#guard sample.decode [0, 3, 0, 0x24, 0, 0x26] ==
  [([0, 3], some " "), ([0, 0x24], some "A"), ([0, 0x26], some "C")]
#guard sample.lookup [0, 0x11] == some (String.ofList [Char.ofNat 0xFB01])
#guard sample.lookup [0, 0x12] == some (String.ofList [Char.ofNat 0x1D400])
#guard sample.lookup [0, 0x30] == some "fl"
#guard sample.lookup [0, 0x32] == some "é"
#guard sample.lookup [0, 0x33] == none
-- odd trailing byte: a 1-byte partial code, still consumed
#guard sample.codes [0, 3, 7] == [[0, 3], [7]]

/-- Mixed 1- and 2-byte codespace (§9.7.6.2 example shape). -/
private def mixed : CMap := parse (b "2 begincodespacerange <00> <80> <8140> <9FFC> endcodespacerange
1 beginbfchar <8141> <3042> endbfchar 1 beginbfrange <41> <42> <0061> endbfrange")

#guard mixed.codes [0x41, 0x81, 0x41, 0x42] == [[0x41], [0x81, 0x41], [0x42]]
-- 13.69: the compiled `codesOf` (array loop) agrees with `codes` on the byte list
#guard [[0x41, 0x81, 0x41, 0x42], [0x81], [0x81, 0x41, 0x81], [], [0xA0, 0x41, 0x41]].all fun l =>
  mixed.codesOf l.toByteArray == mixed.codes l && sample.codesOf l.toByteArray == sample.codes l
#guard (mixed.decode [0x41, 0x81, 0x41]).map (·.2) ==
  [some "a", some (String.ofList [Char.ofNat 0x3042])]
-- broken input: lexical garbage skipped, entries kept
#guard (parse (b "1 beginbfchar <01> <0041> ) endbfchar 1 beginbfchar <02> <0042> endbfchar")).lookup
  [2] == some "B"
#guard (parse (b "/Foo usecmap")).usecmap == some "Foo"
#guard (parse (b "")).codes [1, 2] == [[1], [2]]
-- carry into the previous byte
#guard (parse (b "1 beginbfrange <00> <02> <00FF> endbfrange")).lookup [1] ==
  some (String.ofList [Char.ofNat 0x100])

-- 13.39: overlapping ranges answer as the scan (first in file order); past the end of a short
-- array range the next range that covers the code answers
private def ovl : CMap := parse (b "1 begincodespacerange <0000> <FFFF> endcodespacerange
4 beginbfrange <0010> <0020> <0041> <0005> <0012> [<0061> <0062>] <0000> <00FF> <0030>
<0100> <00FF> <0041> endbfrange 1 beginbfrange <05> <06> <0078> endbfrange")

#guard ovl.rindex.ok
#guard ovl.lookup [0, 0x10] == some "A" && ovl.lookup [0, 0x15] == some "F"
#guard ovl.lookup [0, 0x05] == some "a" && ovl.lookup [0, 0x06] == some "b"
#guard ovl.lookup [0, 0x07] == some "7" && ovl.lookup [0, 0x30] == some "`"
#guard ovl.lookup [1, 0x00] == none && ovl.lookup [5] == some "x" && ovl.lookup [7] == none
#guard ovl.lookup [0, 0, 5] == none && ovl.lookup [] == none
#guard (List.range 0x300).all fun i =>
  let c := [UInt8.ofNat (i / 256), UInt8.ofNat i]
  ovl.lookup c == ovl.lookupList c && ovl.lookup [UInt8.ofNat i] == ovl.lookupList [UInt8.ofNat i]
-- the default (unbuilt) index falls back to the scan
#guard ({ ovl with rindex := {} }).lookup [0, 0x07] == some "7"
-- repeated and mixed codespace ranges: the buckets hold each range once
private def csRep : CMap := parse (b "4 begincodespacerange <00> <80> <8140> <9FFC> <00> <80>
<8140> <9FFC> endcodespacerange")
#guard csRep.csIndex.b1.length == 1 && csRep.csIndex.b2.length == 1
#guard csRep.codes [0x41, 0x81, 0x41, 0x42, 0xA0, 0x41] == [[0x41], [0x81, 0x41], [0x42], [0xA0], [0x41]]
#guard (List.range 0x400).all fun i =>
  let c := [UInt8.ofNat (i / 4), UInt8.ofNat (i * 37)]
  csRep.codeLen c == csRep.codeLenList c && mixed.codeLen c == mixed.codeLenList c

-- 13.48: a code mapped more than once: the last entry in file order wins (within a block, across
-- blocks, codes of different lengths kept apart); a `bfchar` still answers before a `bfrange`
private def dup : CMap := parse (b "3 beginbfchar <0041> <0061> <0042> <0062> <0041> <0063>
endbfchar 1 beginbfchar <0042> <0064> endbfchar 2 beginbfchar <41> <0078> <0041> <0065>
endbfchar 1 beginbfrange <0040> <0050> <0030> endbfrange")
#guard dup.table.size == 3
#guard dup.lookup [0, 0x41] == some "e" && dup.lookup [0, 0x42] == some "d"
#guard dup.lookup [0x41] == some "x" && dup.lookup [0, 0x43] == some "3"
#guard [[0, 0x41], [0, 0x42], [0x41], [0, 0x43], [0, 0x51], [1]].all fun c =>
  dup.lookup c == dup.lookupSpec c && dup.lookupList c == dup.lookupSpec c
-- many copies of one code: one table entry, the last text
#guard
  let m := parse (b (String.join ((List.range 3000).map fun i =>
    s!"1 beginbfchar <01> <00{if i == 2999 then "42" else "41"}> endbfchar\n")))
  m.table.size == 1 && m.lookup [1] == some "B" && m.chars.length == 3000

end Tests

end SafePdf.Core.Font.CMap
