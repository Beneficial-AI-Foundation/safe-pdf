import SafePdf.Core.Token

/-!
# Efficient tokenizer (Plan.md §5.1 step 2, §6 Phase 1; ISO 32000-2 §7.2–7.3)

The efficient lexer over a `ByteArray` and a byte position. It implements the interface
contract of `SafePdf/Core/Token.lean`:

`Core.Lex.next : ByteArray → Nat → Except LexError (Option (Token × Nat))`

skips whitespace and comments, then returns the next token and the position just after it,
or `none` at end of input. Error offsets are absolute: the offset of the first byte of the
offending token. Task 1.6 proves it equal to the denotational spec `Spec.Lex.next`.

## Structure (for the equivalence proof, task 1.6)

Every scanner is a small function recursive on the position with the measure
`bytes.size - pos`; each step advances by at least one byte, and lookahead is at most one
byte beyond the current one (two for a name `#xx` escape and three for octal string
escapes, which are consumed, never re-read).

* `skipWs bytes pos inComment` — whitespace and comments; `inComment` is the only state.
* `readRun bytes pos acc` — maximal run of regular bytes; `acc` is the run read so far in
  **reverse**, reversed once at the end.
* `classifyRun` / `parseNumber` / `readDigits` — pure functions on the run (a `List UInt8`),
  structural recursion; numbers accumulate their mantissa over all digits.
* `litStr bytes pos depth acc` — literal string body after `(`; `escapeAt`/`octalAt` decode
  one escape. `acc` reversed; result `none` means unterminated.
* `hexStr bytes pos hi acc` — hex string body after `<`; `hi` is a pending high nibble.
* `nameRun bytes pos acc` — name body after `/`; errors are reported at the first offending
  `#` in left-to-right order.
* `next bytes pos = tokenAt bytes (skipWs bytes pos false)`; `tokenAt` checks bounds and
  calls `tokenOf bytes p bytes[p]`, a plain `if` chain on the first byte (no `let`s, so
  `split` works on it); `runToken` turns a regular run into a number/keyword token.
* `lexAll` repeats `next` (`termination_by bytes.size - pos`, progress from `next_pos`).

All payload accumulators are reversed lists (`b :: acc`), finished with `List.reverse`.

* `nextT bytes tb pos` (task 13.47) is `next` with a lazily built table of literal-string ends
  (`LitTable`, one backward pass): an unterminated `(` is reported without scanning to the end
  of the input, for callers that resume after a lexer error; `nextA` switches to it once a
  caller has met its first unterminated string. Task 13.52: the table is packed in 32-bit words
  (`rd32`, `wr32`); `nextU` (`nextA` before arming) answers an unterminated `(` with an
  allocation-free scan; `tokenAtT` is `tokenAt` with the table.
* `badEnd bytes k` (task 13.52): the first position of the regular run from `k` whose suffix of
  the run is a token (`badLoop`, one backward pass with the summary `NumSt`); every position
  before it is a `badNumber` error at that position (`badEnd_bad`), so a caller that resumes one
  byte after a lexer error can jump over a malformed run like `++++…` at once.

Proven: `tokenAt_pos` and `next_pos` (a returned position is strictly after the input
position and at most the input size) and their helper bounds; `nextT_eq` (`nextT` is `next`),
from `litStr_map_snd`, `litEnd_add` and `LitTable.look_eq`, and `nextA_eq`. Task 13.52:
`rd32_wr32_eq`, `rd32_wr32_lt`, `litBuild_inv`, `LitTable.look_eq` (packed table), `nextU_eq`,
`tokenAtT_eq`, `classifyRun_of_headOk`, `parseNumber_none`, `readRun_eq`, `next_of_regular`,
`badLoop_bad`, `badEnd_bad`, `next_ge`. Task 13.56: `tokenAtU_eq`, and the `@[csimp]` lemmas
`next_eq_nextU`, `tokenAt_eq_tokenAtU`: every compiled caller of `next` and `tokenAt` runs the
allocation-free `nextU`/`tokenAtU`, so an unterminated string never builds a decoded copy.

Task 13.61 (long numbers): a number run longer than `maxNumberLen` (255) bytes is a `badNumber`
(`parseNumber_long`; the spec's `lexNumber` has the same guard, so `next_eq` is unchanged). Before,
a run of `n` digits cost `O(n²)` (`readDigits` grows the mantissa digit by digit) and its scale
fed unbounded powers of ten downstream. Proven: `parseNumber_bounds`, `next_bounds`,
`tokenAt_bounds`, `nextT_bounds`, `nextA_bounds`, `tokenAtT_bounds`, `lexAll_bounds` (every lexed
integer has `|i| < 10 ^ maxNumberLen`, every real `scale ≤ maxNumberLen` and
`|mantissa| < 10 ^ maxNumberLen`); `tokenOfF_eq` and the `@[csimp]` lemma `tokenOf_eq_tokenOfF`
(the compiled lexer refuses an over-long number after reading `maxNumberLen` bytes of it, without
building the run's list); `badEnd` also skips the positions whose suffix of the run is too long
(`NumSt.len`, `badEnd_bad` unchanged), so callers that resume after an error stay linear.

Task 13.64 (long keywords and names): a keyword run longer than `maxKeywordLen` (255) bytes and a
name whose run after `/` is longer than `maxNameLen` (255) bytes are `badNumber` errors too (the
spec's `nextAt` has the same checks, so `next_eq` is unchanged). Before, such a token built a
`List UInt8` of its whole run (about 24 bytes of heap per input byte: 1.6 GB for a 64 MiB keyword
or name). `tokenOf` decides a name's length with `regularFor` (at most `maxNameLen + 1` bytes
read, `regularFor_eq`) before decoding it; `tokenOfF` refuses an over-long keyword after reading
`maxKeywordLen` bytes (`kwStart`, `tokenOfF_eq`); `headOk` also rejects a too-long keyword
suffix, so `badEnd` jumps over the run of a long keyword or name at once. Proven: `regularFor_eq`,
`nameRun_length`, `classifyRun_len`, `tokenOf_len`, `next_len`, `lexAll_len` (every lexed keyword
has at most `maxKeywordLen` bytes and every name at most `maxNameLen`, `LenBounded`). Literal and
hex strings stay unbounded (real files carry large strings): since task 13.67b their payload is a
`ByteArray` in `Token` and `PdfObject`, and the compiled lexer decodes a string into an array
pre-sized from an allocation-free scan (`tokenOfS`, reached from `tokenOfF`; `litStrB_eq`,
`hexStrB_eq`, `tokenOfS_eq`), one byte per decoded byte: a 64 MiB literal string in a page
dictionary costs about 205 MB for the whole run of `inspect` instead of 1.67 GB.
-/

namespace SafePdf.Core.Lex

open SafePdf

/-! ## Byte classes (ISO 32000-2 §7.2.3) -/

/-- PDF whitespace: NUL, TAB, LF, FF, CR, SP. -/
def isWhite (b : UInt8) : Bool :=
  b == 0 || b == 9 || b == 10 || b == 12 || b == 13 || b == 32

/-- PDF delimiters: `( ) < > [ ] { } / %`. -/
def isDelim (b : UInt8) : Bool :=
  b == 40 || b == 41 || b == 60 || b == 62 || b == 91 || b == 93 || b == 123 || b == 125 ||
    b == 47 || b == 37

/-- Regular bytes: neither whitespace nor delimiter. -/
def isRegular (b : UInt8) : Bool := !isWhite b && !isDelim b

/-- ASCII decimal digit `0`–`9`. -/
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- ASCII octal digit `0`–`7`. -/
def isOctal (b : UInt8) : Bool := 48 ≤ b && b ≤ 55

/-- The value of a hex digit `0-9a-fA-F`, or `none`. -/
def hexVal? (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else none

/-! ## Whitespace and comments -/

/-- Skip whitespace and comments from `pos`; returns the position of the first byte that is
neither, or `bytes.size`. `inComment` is true inside a comment (which ends before CR/LF). -/
def skipWs (bytes : ByteArray) (pos : Nat) (inComment : Bool) : Nat :=
  if h : pos < bytes.size then
    let b := bytes[pos]
    if inComment then skipWs bytes (pos + 1) !(b == 10 || b == 13)
    else if isWhite b then skipWs bytes (pos + 1) false
    else if b == 37 then skipWs bytes (pos + 1) true
    else pos
  else pos
termination_by bytes.size - pos

/-! ## Regular runs: numbers and keywords -/

/-- Read the maximal run of regular bytes from `pos`, onto the reversed accumulator `acc`.
Returns the run (in order) and the position after it. -/
def readRun (bytes : ByteArray) (pos : Nat) (acc : List UInt8) : List UInt8 × Nat :=
  if h : pos < bytes.size then
    let b := bytes[pos]
    if isRegular b then readRun bytes (pos + 1) (b :: acc) else (acc.reverse, pos)
  else (acc.reverse, pos)
termination_by bytes.size - pos

/-- Read leading decimal digits: `readDigits l m n` returns `(m', n', rest)` where `m'` is `m`
extended by the digits (`m * 10 + d` each), `n'` is `n` plus their count, and `rest` the
remaining list. -/
def readDigits : List UInt8 → Nat → Nat → Nat × Nat × List UInt8
  | [], m, n => (m, n, [])
  | b :: rest, m, n =>
    if isDigit b then readDigits rest (m * 10 + (b - 48).toNat) (n + 1) else (m, n, b :: rest)

/-- Strip an optional leading sign: `(negative?, rest)`. -/
def splitSign (l : List UInt8) : Bool × List UInt8 :=
  match l with
  | b :: r => if b == 43 then (false, r) else if b == 45 then (true, r) else (false, l)
  | [] => (false, [])

/-- Apply a sign to a natural number. -/
def applySign (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else (m : Int)

/-- Parse a whole run as a number `[+-]?(digits)?(\.(digits)?)?` with at least one digit:
`Token.int` without a `.`, else `Token.real` of the normalized decimal over all digits. A run
longer than `maxNumberLen` bytes is not a number (task 13.61; `parseNumber_bounds`). -/
def parseNumber (l : List UInt8) : Option Token :=
  if maxNumberLen < l.length then none else
  let (neg, l1) := splitSign l
  let (m1, n1, l2) := readDigits l1 0 0
  match l2 with
  | [] => if n1 = 0 then none else some (.int (applySign neg m1))
  | b :: l3 =>
    if b == 46 then
      let (m2, n2, l4) := readDigits l3 m1 0
      if l4.isEmpty && n1 + n2 != 0 then
        some (.real (Decimal.normalize ⟨applySign neg m2, n2⟩))
      else none
    else none

/-- **A run longer than `maxNumberLen` is not a number** (task 13.61). -/
theorem parseNumber_long {l : List UInt8} (h : maxNumberLen < l.length) : parseNumber l = none := by
  unfold parseNumber
  simp only [h, ↓reduceIte]

/-- Classify a regular run: one starting with `+ - .` or a digit must be a number (else
`badNumber`); any other run is a keyword, unless it is longer than `maxKeywordLen` bytes
(`badNumber`, task 13.64). -/
def classifyRun (run : List UInt8) : Except LexErrorKind Token :=
  match run with
  | b :: _ =>
    if b == 43 || b == 45 || b == 46 || isDigit b then
      match parseNumber run with
      | some t => .ok t
      | none => .error .badNumber
    else if maxKeywordLen < run.length then .error .badNumber
    else .ok (.keyword run)
  | [] => .ok (.keyword [])

/-! ## Literal strings (§7.3.4.2) -/

/-- Octal escape: `q` is the position of the first octal digit `c`; read up to two more
octal digits. Returns the byte (value mod 256) and the position after the digits. -/
def octalAt (bytes : ByteArray) (q : Nat) (c : UInt8) : UInt8 × Nat :=
  let v0 := (c - 48).toNat
  match bytes[q + 1]? with
  | some d1 =>
    if isOctal d1 then
      let v1 := v0 * 8 + (d1 - 48).toNat
      match bytes[q + 2]? with
      | some d2 =>
        if isOctal d2 then (UInt8.ofNat (v1 * 8 + (d2 - 48).toNat), q + 3)
        else (UInt8.ofNat v1, q + 2)
      | none => (UInt8.ofNat v1, q + 2)
    else (UInt8.ofNat v0, q + 1)
  | none => (UInt8.ofNat v0, q + 1)

/-- Decode the escape whose escaped byte `c` is at position `q` (just after the backslash).
Returns the decoded byte (`none` for a line continuation) and the position after it. -/
def escapeAt (bytes : ByteArray) (q : Nat) (c : UInt8) : Option UInt8 × Nat :=
  if c == 110 then (some 10, q + 1)        -- `n`
  else if c == 114 then (some 13, q + 1)   -- `r`
  else if c == 116 then (some 9, q + 1)    -- `t`
  else if c == 98 then (some 8, q + 1)     -- `b`
  else if c == 102 then (some 12, q + 1)   -- `f`
  else if isOctal c then
    let r := octalAt bytes q c
    (some r.1, r.2)
  else if c == 13 then (none, if bytes[q + 1]? == some 10 then q + 2 else q + 1)
  else if c == 10 then (none, q + 1)
  else (some c, q + 1)                     -- `(`, `)`, `\` and any other byte

/-- `octalAt` consumes at least the first digit. -/
theorem lt_octalAt (bytes : ByteArray) (q : Nat) (c : UInt8) : q < (octalAt bytes q c).2 := by
  unfold octalAt
  split
  · split
    · split
      · split <;> simp
      · simp
    · simp
  · simp

/-- `escapeAt` consumes at least the escaped byte. -/
theorem lt_escapeAt (bytes : ByteArray) (q : Nat) (c : UInt8) :
    q < (escapeAt bytes q c).2 := by
  unfold escapeAt
  repeat' split
  all_goals simp [lt_octalAt]

/-- Push an optional byte onto a reversed accumulator. -/
def pushOpt (o : Option UInt8) (acc : List UInt8) : List UInt8 :=
  match o with
  | some x => x :: acc
  | none => acc

/-- Literal string body from `pos` (after the opening `(`) at nesting `depth` (starting at
`1`), onto the reversed accumulator `acc`. Returns the decoded bytes and the position after
the closing `)`, or `none` if the input ends first. -/
def litStr (bytes : ByteArray) (pos depth : Nat) (acc : List UInt8) :
    Option (List UInt8 × Nat) :=
  if h : pos < bytes.size then
    let b := bytes[pos]
    if b == 92 then
      if h1 : pos + 1 < bytes.size then
        let r := escapeAt bytes (pos + 1) bytes[pos + 1]
        litStr bytes r.2 depth (pushOpt r.1 acc)
      else none
    else if b == 40 then litStr bytes (pos + 1) (depth + 1) (b :: acc)
    else if b == 41 then
      if depth ≤ 1 then some (acc.reverse, pos + 1)
      else litStr bytes (pos + 1) (depth - 1) (b :: acc)
    else if b == 13 then
      litStr bytes (if bytes[pos + 1]? == some 10 then pos + 2 else pos + 1) depth (10 :: acc)
    else litStr bytes (pos + 1) depth (b :: acc)
  else none
termination_by bytes.size - pos
decreasing_by
  all_goals first
    | omega
    | (have := lt_escapeAt bytes (pos + 1) bytes[pos + 1]; omega)
    | (split <;> omega)

/-! ## Hex strings (§7.3.4.3) -/

/-- Hex string body from `pos` (after `<`); `hi` is a pending high nibble, `acc` the reversed
decoded bytes. Returns the bytes and the position after `>`. -/
def hexStr (bytes : ByteArray) (pos : Nat) (hi : Option UInt8) (acc : List UInt8) :
    Except LexErrorKind (List UInt8 × Nat) :=
  if h : pos < bytes.size then
    let b := bytes[pos]
    if b == 62 then .ok ((pushOpt (hi.map (· * 16)) acc).reverse, pos + 1)
    else if isWhite b then hexStr bytes (pos + 1) hi acc
    else
      match hexVal? b with
      | some v =>
        match hi with
        | none => hexStr bytes (pos + 1) (some v) acc
        | some x => hexStr bytes (pos + 1) none ((x * 16 + v) :: acc)
      | none => .error .badHexDigit
  else .error .unterminatedHexString
termination_by bytes.size - pos

/-! ## Names (§7.3.5) -/

/-- Name body from `pos` (after `/`): the maximal run of regular bytes with `#xx` decoded,
onto the reversed accumulator `acc`. Returns the name bytes and the position after it. -/
def nameRun (bytes : ByteArray) (pos : Nat) (acc : List UInt8) :
    Except LexErrorKind (List UInt8 × Nat) :=
  if h : pos < bytes.size then
    let b := bytes[pos]
    if !isRegular b then .ok (acc.reverse, pos)
    else if b == 35 then
      match (bytes[pos + 1]?).bind hexVal?, (bytes[pos + 2]?).bind hexVal? with
      | some v1, some v2 =>
        let d := v1 * 16 + v2
        if d == 0 then .error .nulInName else nameRun bytes (pos + 3) (d :: acc)
      | _, _ => .error .badNameEscape
    else nameRun bytes (pos + 1) (b :: acc)
  else .ok (acc.reverse, pos)
termination_by bytes.size - pos

/-! ## The tokenizer -/

/-- Whether the `n` bytes from `i` all exist and are regular (reads at most `n` bytes; task 13.61,
moved up in task 13.64 for the name bound in `tokenOf`). -/
def regularFor (bytes : ByteArray) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 =>
    if h : i < bytes.size then isRegular bytes[i] && regularFor bytes (i + 1) n else false

/-- Lift a sub-scanner result to a token result, reporting errors at absolute offset
`start`. -/
def liftAt (start : Nat) (mk : List UInt8 → Token) :
    Except LexErrorKind (List UInt8 × Nat) → Except LexError (Option (Token × Nat))
  | .ok (s, q) => .ok (some (mk s, q))
  | .error k => .error { offset := start, kind := k }

/-- A keyword or number token from a regular run and its end position; a malformed number
is reported at offset `p`. -/
def runToken (p : Nat) : List UInt8 × Nat → Except LexError (Option (Token × Nat))
  | (run, q) =>
    match classifyRun run with
    | .ok t => .ok (some (t, q))
    | .error k => .error { offset := p, kind := k }

/-- The token whose first byte `b` is at position `p` (`b = bytes[p]`). Whitespace and `%`
never occur here (they were skipped), so the final branch sees a regular byte. A name whose run
after `/` is longer than `maxNameLen` bytes is a `badNumber` (task 13.64), found by reading at
most `maxNameLen + 1` bytes of the run (`regularFor`), before the name is decoded. -/
def tokenOf (bytes : ByteArray) (p : Nat) (b : UInt8) : Except LexError (Option (Token × Nat)) :=
  if b == 91 then .ok (some (.arrayOpen, p + 1))
  else if b == 93 then .ok (some (.arrayClose, p + 1))
  else if b == 123 then .ok (some (.braceOpen, p + 1))
  else if b == 125 then .ok (some (.braceClose, p + 1))
  else if b == 60 then
    if bytes[p + 1]? == some 60 then .ok (some (.dictOpen, p + 2))
    else liftAt p (fun s => .hexString s.toByteArray) (hexStr bytes (p + 1) none [])
  else if b == 62 then
    if bytes[p + 1]? == some 62 then .ok (some (.dictClose, p + 2))
    else .error { offset := p, kind := .unexpectedDelimiter }
  else if b == 40 then
    match litStr bytes (p + 1) 1 [] with
    | some (s, q) => .ok (some (.litString s.toByteArray, q))
    | none => .error { offset := p, kind := .unterminatedString }
  else if b == 41 then .error { offset := p, kind := .unexpectedDelimiter }
  else if b == 47 then
    if regularFor bytes (p + 1) (maxNameLen + 1) then .error { offset := p, kind := .badNumber }
    else liftAt p (fun s => .name ⟨s⟩) (nameRun bytes (p + 1) [])
  else runToken p (readRun bytes (p + 1) [b])

/-! ## Regular runs as lists (task 13.52; moved up in task 13.61) -/

/-- The bytes of the regular run from `pos` (specification; `readRun_eq`). -/
def runList (bytes : ByteArray) (pos : Nat) : List UInt8 :=
  if h : pos < bytes.size then
    if isRegular bytes[pos] then bytes[pos] :: runList bytes (pos + 1) else []
  else []
termination_by bytes.size - pos

/-- The end of the regular run from `pos` (`readRun` without the bytes; `readRun_eq`). -/
def runEnd (bytes : ByteArray) (pos : Nat) : Nat :=
  if h : pos < bytes.size then
    if isRegular bytes[pos] then runEnd bytes (pos + 1) else pos
  else pos
termination_by bytes.size - pos

/-- `readRun` is the run and its end, after the accumulator. -/
theorem readRun_eq (bytes : ByteArray) (pos : Nat) (acc : List UInt8) :
    readRun bytes pos acc = (acc.reverse ++ runList bytes pos, runEnd bytes pos) := by
  fun_induction readRun bytes pos acc with
  | case1 p acc h b hr ih =>
    rw [ih]
    conv => rhs; rw [runList, runEnd, dite_eq_left h, dite_eq_left h]
    simp [b, hr]
  | case2 p acc h b hr =>
    conv => rhs; rw [runList, runEnd, dite_eq_left h, dite_eq_left h]
    simp [b, hr]
  | case3 p acc h =>
    conv => rhs; rw [runList, runEnd, dite_eq_right h, dite_eq_right h]
    simp

/-- Inside the run from `k`: in bounds, regular, the same run end, one byte more of the run. -/
theorem runEnd_inside (bytes : ByteArray) (k : Nat) : ∀ q, k ≤ q → q < runEnd bytes k →
    ∃ h : q < bytes.size, isRegular bytes[q] = true ∧ runEnd bytes q = runEnd bytes k ∧
      runList bytes q = bytes[q] :: runList bytes (q + 1) := by
  fun_induction runEnd bytes k with
  | case1 p h hr ih =>
    intro q hq hlt
    by_cases hqp : q = p
    · subst hqp
      refine ⟨h, hr, ?_, ?_⟩
      · rw [runEnd, dite_eq_left h, ite_eq_left hr]
      · rw [runList, dite_eq_left h, ite_eq_left hr]
    · exact ih q (by omega) hlt
  | case2 p h hr => intro q hq hlt; omega
  | case3 p h => intro q hq hlt; omega

/-- The run ends at its end. -/
theorem runList_runEnd (bytes : ByteArray) (k : Nat) : runList bytes (runEnd bytes k) = [] := by
  fun_induction runEnd bytes k with
  | case1 p h hr ih => exact ih
  | case2 p h hr => rw [runList, dite_eq_left h, ite_eq_right hr]
  | case3 p h => rw [runList, dite_eq_right h]

/-- The run from `k` ends at or after `k`. -/
theorem le_runEnd (bytes : ByteArray) (k : Nat) : k ≤ runEnd bytes k := by
  fun_induction runEnd bytes k <;> omega

/-! ## Over-long number runs, refused without reading them (task 13.61)

`parseNumber` refuses a run longer than `maxNumberLen` bytes, but `tokenOf` first reads the whole
run into a list (three machine words per byte) before `classifyRun` looks at it. `tokenOfF`
checks the `maxNumberLen` bytes after a number's first byte first and reports the `badNumber`
at once when they are all regular; `tokenOfF_eq` proves it equal to `tokenOf`, and the
`@[csimp]` lemma below makes every compiled caller (`tokenAt`, `next`, `nextT`, `nextU`,
`tokenAtT`, `tokenAtU` and through them every parser) run it, so one lexer step reads at most
`maxNumberLen + 1` bytes of a number run, whatever its length. -/

/-- `regularFor` true: the run from `i` has at least `n` bytes. -/
theorem le_runList_length_of_regularFor (bytes : ByteArray) :
    ∀ (n i : Nat), regularFor bytes i n = true → n ≤ (runList bytes i).length
  | 0, _, _ => Nat.zero_le _
  | n + 1, i, h => by
    unfold regularFor at h
    split at h
    · rename_i hi
      simp only [Bool.and_eq_true] at h
      rw [runList, dite_eq_left hi, ite_eq_left h.1]
      have := le_runList_length_of_regularFor bytes n (i + 1) h.2
      simp only [List.length_cons]
      omega
    · cases h

/-- **`regularFor` decides the run length** (task 13.64): the `n` bytes from `i` are all regular
exactly when the run from `i` has at least `n` bytes. -/
theorem regularFor_eq (bytes : ByteArray) :
    ∀ (n i : Nat), regularFor bytes i n = decide (n ≤ (runList bytes i).length)
  | 0, _ => by simp [regularFor]
  | n + 1, i => by
    unfold regularFor
    split
    · rename_i hi
      rw [runList, dite_eq_left hi, regularFor_eq bytes n (i + 1)]
      by_cases hr : isRegular bytes[i] = true
      · simp [hr]
      · simp [hr]
    · rename_i hi
      rw [runList, dite_eq_right hi]
      simp

/-- A byte that starts a number is none of the bytes `tokenOf` dispatches on. -/
theorem numStart_facts : ∀ b : UInt8, (b == 43 || b == 45 || b == 46 || isDigit b) = true →
    (b == 91) = false ∧ (b == 93) = false ∧ (b == 123) = false ∧ (b == 125) = false ∧
    (b == 60) = false ∧ (b == 62) = false ∧ (b == 40) = false ∧ (b == 41) = false ∧
    (b == 47) = false := by
  decide

/-- A byte that starts a keyword run in `tokenOf`: none of the bytes it dispatches on, and not
the start of a number (task 13.64). -/
def kwStart (b : UInt8) : Bool :=
  !(b == 91 || b == 93 || b == 123 || b == 125 || b == 60 || b == 62 || b == 40 || b == 41 ||
    b == 47 || b == 43 || b == 45 || b == 46 || isDigit b)

/-- A keyword start is none of the bytes `tokenOf` dispatches on, and no number start. -/
theorem kwStart_facts : ∀ b : UInt8, kwStart b = true →
    (b == 91) = false ∧ (b == 93) = false ∧ (b == 123) = false ∧ (b == 125) = false ∧
    (b == 60) = false ∧ (b == 62) = false ∧ (b == 40) = false ∧ (b == 41) = false ∧
    (b == 47) = false ∧ (b == 43 || b == 45 || b == 46 || isDigit b) = false := by
  decide

/-- The end of a literal string body: `litStr` without the decoded bytes (the same steps;
`litStr_map_snd`). `none` means unterminated. -/
def litEnd (bytes : ByteArray) (pos depth : Nat) : Option Nat :=
  if h : pos < bytes.size then
    let b := bytes[pos]
    if b == 92 then
      if h1 : pos + 1 < bytes.size then
        let r := escapeAt bytes (pos + 1) bytes[pos + 1]
        litEnd bytes r.2 depth
      else none
    else if b == 40 then litEnd bytes (pos + 1) (depth + 1)
    else if b == 41 then
      if depth ≤ 1 then some (pos + 1)
      else litEnd bytes (pos + 1) (depth - 1)
    else if b == 13 then
      litEnd bytes (if bytes[pos + 1]? == some 10 then pos + 2 else pos + 1) depth
    else litEnd bytes (pos + 1) depth
  else none
termination_by bytes.size - pos
decreasing_by
  all_goals first
    | omega
    | (have := lt_escapeAt bytes (pos + 1) bytes[pos + 1]; omega)
    | (split <;> omega)

/-- Position of the first `>` from `pos`: a capacity hint for `hexStrB` (task 13.67b), read
without allocating. -/
def hexEnd (bytes : ByteArray) (pos : Nat) : Option Nat :=
  if h : pos < bytes.size then
    if bytes[pos] == 62 then some pos else hexEnd bytes (pos + 1)
  else none
termination_by bytes.size - pos

/-! ## Packed string payloads (task 13.67b)

`Token.litString`/`hexString` carry a `ByteArray`. `tokenOf` (the reference, proved against the
spec lexer) decodes into a `List UInt8` and packs it; the compiled lexer (`tokenOfF`, through
`tokenOfS`) decodes straight into a byte array pre-sized from an allocation-free scan (`litEnd`,
`hexEnd`), so a decoded string costs one byte per byte instead of a list cell (24 bytes) plus its
reversed copy. A doubling `push` without the hint would peak at about three times the final
size. The capacity is only a runtime hint: `ByteArray.emptyWithCapacity c` is definitionally
`ByteArray.empty`. -/

/-- Push an optional byte onto a packed accumulator. -/
def pushOptB (o : Option UInt8) (acc : ByteArray) : ByteArray :=
  match o with
  | some x => acc.push x
  | none => acc

/-- `litStr` onto a packed accumulator (`litStrB_eq`). -/
def litStrB (bytes : ByteArray) (pos depth : Nat) (acc : ByteArray) :
    Option (ByteArray × Nat) :=
  if h : pos < bytes.size then
    let b := bytes[pos]
    if b == 92 then
      if h1 : pos + 1 < bytes.size then
        let r := escapeAt bytes (pos + 1) bytes[pos + 1]
        litStrB bytes r.2 depth (pushOptB r.1 acc)
      else none
    else if b == 40 then litStrB bytes (pos + 1) (depth + 1) (acc.push b)
    else if b == 41 then
      if depth ≤ 1 then some (acc, pos + 1)
      else litStrB bytes (pos + 1) (depth - 1) (acc.push b)
    else if b == 13 then
      litStrB bytes (if bytes[pos + 1]? == some 10 then pos + 2 else pos + 1) depth (acc.push 10)
    else litStrB bytes (pos + 1) depth (acc.push b)
  else none
termination_by bytes.size - pos
decreasing_by
  all_goals first
    | omega
    | (have := lt_escapeAt bytes (pos + 1) bytes[pos + 1]; omega)
    | (split <;> omega)

/-- `hexStr` onto a packed accumulator (`hexStrB_eq`). -/
def hexStrB (bytes : ByteArray) (pos : Nat) (hi : Option UInt8) (acc : ByteArray) :
    Except LexErrorKind (ByteArray × Nat) :=
  if h : pos < bytes.size then
    let b := bytes[pos]
    if b == 62 then .ok (pushOptB (hi.map (· * 16)) acc, pos + 1)
    else if isWhite b then hexStrB bytes (pos + 1) hi acc
    else
      match hexVal? b with
      | some v =>
        match hi with
        | none => hexStrB bytes (pos + 1) (some v) acc
        | some x => hexStrB bytes (pos + 1) none (acc.push (x * 16 + v))
      | none => .error .badHexDigit
  else .error .unterminatedHexString
termination_by bytes.size - pos

/-- `pushOptB` against `pushOpt` on the reversed list. -/
theorem pushOptB_rev (o : Option UInt8) (acc : ByteArray) :
    (pushOptB o acc).data.toList.reverse = pushOpt o acc.data.toList.reverse := by
  cases o <;> simp [pushOptB, pushOpt]

/-- **`litStrB` is `litStr`**, packed. -/
theorem litStrB_eq (bytes : ByteArray) (pos depth : Nat) (acc : ByteArray) :
    litStrB bytes pos depth acc =
      (litStr bytes pos depth acc.data.toList.reverse).map (fun r => (r.1.toByteArray, r.2)) := by
  -- the rewrite rules as hypotheses: each case uses a different subset (`simp_all` picks them
  -- up), so a `simp_all [..]` list would trip the unused-argument linter
  have := @pushOptB_rev; have := @data_toList_push; have := @toByteArray_data_toList
  fun_induction litStrB bytes pos depth acc <;> (conv => rhs; rw [litStr]) <;>
    (try simp_all +zetaDelta) <;> (repeat' split) <;> first | omega | simp_all +zetaDelta

/-- **`hexStrB` is `hexStr`**, packed. -/
theorem hexStrB_eq (bytes : ByteArray) (pos : Nat) (hi : Option UInt8) (acc : ByteArray) :
    hexStrB bytes pos hi acc =
      (hexStr bytes pos hi acc.data.toList.reverse).map (fun r => (r.1.toByteArray, r.2)) := by
  fun_induction hexStrB bytes pos hi acc
  case case6 p hi acc h =>
    rw [hexStr]; simp [show ¬ p < bytes.size by omega, Except.map]
  all_goals (conv => rhs; rw [hexStr])
  all_goals simp_all +zetaDelta [Except.map]
  all_goals rw [← pushOptB_rev, List.reverse_reverse, toByteArray_data_toList]

/-- The string branches of `tokenOf` with packed accumulators, pre-sized from an
allocation-free scan (task 13.67b; `tokenOfS_eq`). -/
def tokenOfS (bytes : ByteArray) (p : Nat) (b : UInt8) : Except LexError (Option (Token × Nat)) :=
  if b == 40 then
    let cap := match litEnd bytes (p + 1) 1 with | some e => e - p | none => 0
    match litStrB bytes (p + 1) 1 (ByteArray.emptyWithCapacity cap) with
    | some (s, q) => .ok (some (.litString s, q))
    | none => .error { offset := p, kind := .unterminatedString }
  else if b == 60 && bytes[p + 1]? != some 60 then
    let cap := match hexEnd bytes (p + 1) with | some e => (e - p) / 2 + 1 | none => 0
    match hexStrB bytes (p + 1) none (ByteArray.emptyWithCapacity cap) with
    | .ok (s, q) => .ok (some (.hexString s, q))
    | .error k => .error { offset := p, kind := k }
  else tokenOf bytes p b

/-- **`tokenOfS` is `tokenOf`.** -/
theorem tokenOfS_eq (bytes : ByteArray) (p : Nat) (b : UInt8) :
    tokenOfS bytes p b = tokenOf bytes p b := by
  unfold tokenOfS
  split
  · rename_i h40
    simp at h40; subst h40
    have e : ∀ c, litStrB bytes (p + 1) 1 (ByteArray.emptyWithCapacity c) =
        (litStr bytes (p + 1) 1 []).map (fun r => (r.1.toByteArray, r.2)) := fun c =>
      litStrB_eq ..
    simp only [e]; simp only [tokenOf]
    cases litStr bytes (p + 1) 1 [] <;> simp
  · split
    · rename_i _ h60
      simp at h60; obtain ⟨rfl, h2⟩ := h60
      have e : ∀ c, hexStrB bytes (p + 1) none (ByteArray.emptyWithCapacity c) =
          (hexStr bytes (p + 1) none []).map (fun r => (r.1.toByteArray, r.2)) := fun c =>
        hexStrB_eq ..
      simp only [e]; simp only [tokenOf]
      cases hexStr bytes (p + 1) none [] <;> simp [h2, liftAt, Except.map]
    · rfl

/-- **`tokenOf` that refuses an over-long number run after reading `maxNumberLen` bytes of it**
(task 13.61), and an over-long keyword run after reading `maxKeywordLen` bytes of it (task
13.64), instead of building the run's list first. Equal to `tokenOf` (`tokenOfF_eq`); the
compiler runs it for `tokenOf` (`tokenOf_eq_tokenOfF`). -/
def tokenOfF (bytes : ByteArray) (p : Nat) (b : UInt8) : Except LexError (Option (Token × Nat)) :=
  if (b == 43 || b == 45 || b == 46 || isDigit b) && regularFor bytes (p + 1) maxNumberLen then
    .error { offset := p, kind := .badNumber }
  else if kwStart b && regularFor bytes (p + 1) maxKeywordLen then
    .error { offset := p, kind := .badNumber }
  else tokenOfS bytes p b

/-- **`tokenOfF` is `tokenOf`.** -/
theorem tokenOfF_eq (bytes : ByteArray) (p : Nat) (b : UInt8) :
    tokenOfF bytes p b = tokenOf bytes p b := by
  unfold tokenOfF
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨h91, h93, h123, h125, h60, h62, h40, h41, h47⟩ := numStart_facts b hc.1
    have hlen := le_runList_length_of_regularFor bytes _ _ hc.2
    have hp : parseNumber (b :: runList bytes (p + 1)) = none :=
      parseNumber_long (by simp only [List.length_cons]; omega)
    simp [tokenOf, h91, h93, h123, h125, h60, h62, h40, h41, h47, readRun_eq, runToken,
      classifyRun, hc.1, hp]
  · split
    · rename_i _ hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨h91, h93, h123, h125, h60, h62, h40, h41, h47, hn⟩ := kwStart_facts b hc.1
      have hlen := le_runList_length_of_regularFor bytes _ _ hc.2
      have hl : maxKeywordLen < (runList bytes (p + 1)).length + 1 := by omega
      simp [tokenOf, h91, h93, h123, h125, h60, h62, h40, h41, h47, readRun_eq, runToken,
        classifyRun, hn, hl]
    · exact tokenOfS_eq bytes p b

/-- The compiler runs `tokenOfF` for `tokenOf` (`tokenOfF_eq`); placed before `tokenAt`, the
first compiled caller. -/
@[csimp] theorem tokenOf_eq_tokenOfF : @tokenOf = @tokenOfF := by
  funext bytes p b
  exact (tokenOfF_eq bytes p b).symm

/-- The token starting exactly at `p` (no whitespace skipping): `none` if `p` is at or past
the end of input, else the token and the position just after it. Errors carry offset `p`. -/
def tokenAt (bytes : ByteArray) (p : Nat) : Except LexError (Option (Token × Nat)) :=
  if h : p < bytes.size then tokenOf bytes p bytes[p] else .ok none

/-- The next token at or after `pos`: skip whitespace and comments, then lex one token.
Returns `none` at end of input, else the token and the position just after it. Errors carry
the absolute offset of the token's first byte. -/
def next (bytes : ByteArray) (pos : Nat) : Except LexError (Option (Token × Nat)) :=
  tokenAt bytes (skipWs bytes pos false)

/-! ## Position bounds -/

/-- `skipWs` never moves backwards. -/
theorem le_skipWs (bytes : ByteArray) (pos : Nat) (c : Bool) : pos ≤ skipWs bytes pos c := by
  fun_induction skipWs bytes pos c <;> omega

/-- `readRun` never moves backwards and stays within the input. -/
theorem readRun_bounds (bytes : ByteArray) (pos : Nat) (acc : List UInt8) :
    pos ≤ (readRun bytes pos acc).2 ∧
      (pos ≤ bytes.size → (readRun bytes pos acc).2 ≤ bytes.size) := by
  fun_induction readRun bytes pos acc
  all_goals first | omega | (simp_all; omega) | simp_all

/-- A successful hex string ends after its start and within the input. -/
theorem hexStr_bounds (bytes : ByteArray) (pos : Nat) (hi : Option UInt8) (acc : List UInt8)
    (s : List UInt8) (q : Nat) (h : hexStr bytes pos hi acc = .ok (s, q)) :
    pos < q ∧ q ≤ bytes.size := by
  fun_induction hexStr bytes pos hi acc <;> simp_all <;> omega

/-- A byte lookup that yields something is in bounds. -/
theorem lt_size_of_bind_eq_some {bytes : ByteArray} {i : Nat} {f : UInt8 → Option UInt8}
    {v : UInt8} (h : (bytes[i]?).bind f = some v) : i < bytes.size := by
  apply Classical.byContradiction
  intro hc
  rw [getElem?_neg bytes i hc] at h
  simp at h

/-- A successful name ends at or after its start and within the input. -/
theorem nameRun_bounds (bytes : ByteArray) (pos : Nat) (acc : List UInt8)
    (s : List UInt8) (q : Nat) (h : nameRun bytes pos acc = .ok (s, q)) :
    pos ≤ q ∧ (pos ≤ bytes.size → q ≤ bytes.size) := by
  fun_induction nameRun bytes pos acc
  case case3 =>
    have h2 := lt_size_of_bind_eq_some ‹(bytes[_ + 2]?).bind hexVal? = some _›
    have := ‹nameRun _ _ _ = _ → _› h
    omega
  all_goals first | omega | (simp_all; omega) | (simp_all; done)

/-- A successful literal string ends after its start and within the input. -/
theorem litStr_bounds (bytes : ByteArray) (pos depth : Nat) (acc : List UInt8)
    (s : List UInt8) (q : Nat) (h : litStr bytes pos depth acc = some (s, q)) :
    pos < q ∧ q ≤ bytes.size := by
  fun_induction litStr bytes pos depth acc
  case case1 =>
    rename_i p _ _ _ _ _ _ r ih
    have h1 := ih h
    have h2 : p + 1 < r.2 := lt_escapeAt bytes (p + 1) _
    omega
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
    | (have ih := ‹litStr _ _ _ _ = some (s, q) → _› h
       first | omega | (split at ih <;> omega))

/-- A byte lookup that yields something is in bounds. -/
theorem lt_size_of_getElem?_eq_some {bytes : ByteArray} {i : Nat} {v : UInt8}
    (h : bytes[i]? = some v) : i < bytes.size := by
  apply Classical.byContradiction
  intro hc
  rw [getElem?_neg bytes i hc] at h
  simp at h

/-- A successful `liftAt` comes from a successful sub-scanner with the same end position. -/
theorem liftAt_ok {start : Nat} {mk : List UInt8 → Token}
    {r : Except LexErrorKind (List UInt8 × Nat)} {t : Token} {q : Nat}
    (h : liftAt start mk r = .ok (some (t, q))) : ∃ s, r = .ok (s, q) := by
  match r, h with
  | .ok (s, q'), h =>
    simp only [liftAt, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨s, by rw [h.2]⟩

/-- A successful `runToken` ends where the run ends. -/
theorem runToken_ok {p : Nat} {r : List UInt8 × Nat} {t : Token} {q : Nat}
    (h : runToken p r = .ok (some (t, q))) : q = r.2 := by
  obtain ⟨run, q'⟩ := r
  simp only [runToken] at h
  split at h <;> simp_all

/-- **Progress** of `tokenAt`: a token lexed at `p` ends strictly after `p` and within the
input (the `skipWs`-free part of `next_pos`). -/
theorem tokenAt_pos (bytes : ByteArray) (p : Nat) (t : Token) (q : Nat)
    (h : tokenAt bytes p = .ok (some (t, q))) : p < q ∧ q ≤ bytes.size := by
  unfold tokenAt at h
  by_cases hlt : p < bytes.size
  · rw [dite_eq_left hlt] at h
    generalize bytes[p] = b at h
    unfold tokenOf at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨s, hs⟩ := liftAt_ok h
         first
           | (have := hexStr_bounds _ _ _ _ _ _ hs; omega)
           | (have := nameRun_bounds _ _ _ _ _ hs; omega))
      | (have hq := runToken_ok h
         have := readRun_bounds bytes (p + 1) [b]
         omega)
      | (simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         first
           | omega
           | (have := litStr_bounds _ _ _ _ _ _ ‹litStr _ _ _ _ = _›; omega)
           | (have := lt_size_of_getElem?_eq_some
                (by simpa using ‹(bytes[p + 1]? == some _) = true›)
              omega))
  · rw [dite_eq_right hlt] at h
    simp at h

/-- **Progress.** A token returned by `next bytes pos` ends strictly after `pos` and within
the input. -/
theorem next_pos (bytes : ByteArray) (pos : Nat) (t : Token) (pos' : Nat)
    (h : next bytes pos = .ok (some (t, pos'))) : pos < pos' ∧ pos' ≤ bytes.size := by
  have hp := le_skipWs bytes pos false
  have := tokenAt_pos bytes _ t pos' h
  omega

/-! ## Unterminated literal strings (task 13.47, fuzz finding F6)

A `(` without its `)` makes `next` scan to the end of the input and report `unterminatedString`
at the `(`. A caller that resumes after the error (`CMap.tokenizeAux` one byte later, the content
tokenizer after an inline image's `EI`) meets the next `(` and scans to the end again: `n`
unterminated strings cost `n` times the input. Not every later `(` is unterminated (in `((a)`
the second string closes), so the end of the first scan says nothing about the next one by
itself; but the end of the string at each position is a function of the position alone
(`litEnd bytes x 1`), and `litEnd_add` gives it from the positions after it. `LitTable.build`
fills that table in one backward pass and `nextT` answers an unterminated `(` from it in
`O(1)`. `nextT_eq`: `nextT` is `next`, so callers switch without changing a token or an error.

Cost: the table holds one 32-bit word per input byte (task 13.52; packed into a `ByteArray`
allocated once, `rd32`/`wr32`: 256 MiB for a 64 MiB input, 1 GiB at the 256 MiB stream limit; it
was one `Nat` in an `Array`, a machine word plus the array's growth) and is built at most once per
`Thunk`. A short probe (`litProbe` steps, `litEndF`) settles most strings without it, and
`nextA` lets a caller stay on `nextU` (= `next`) until its first unterminated string, so ordinary
input never builds it; input that does pays one linear pass and that memory. `nextU` reports that
first unterminated string after an allocation-free `litEnd` scan: `next` would build the decoded
list of every byte to the end of the input first (three machine words per byte, 1.5 GiB for
64 MiB). Measured on 64 MiB of `(` through `CMap.tokenize` (`/usr/bin/time -v`, peak RSS):
3.2 GB before task 13.52, 341 MB after (input 64 MiB + table 256 MiB).
-/


/-- `litEnd` is the end position `litStr` returns. -/
theorem litStr_map_snd (bytes : ByteArray) (pos depth : Nat) (acc : List UInt8) :
    (litStr bytes pos depth acc).map Prod.snd = litEnd bytes pos depth := by
  fun_induction litStr bytes pos depth acc <;> rw [litEnd] <;> simp_all +zetaDelta <;>
    intro h <;> omega

/-- At or past the end of input there is no literal end. -/
theorem litEnd_ge {bytes : ByteArray} {pos : Nat} (depth : Nat) (h : bytes.size ≤ pos) :
    litEnd bytes pos depth = none := by
  rw [litEnd, dite_eq_right (by omega)]

/-- **Depth decomposition.** A scan at depth `d + k` runs as the scan at depth `d` until that one
would close, then goes on at depth `k` (both scans take the same steps; only the depth of a `)`
differs). With `d = k = 1`: the string opened by a nested `(` closes first. -/
theorem litEnd_add (bytes : ByteArray) (k : Nat) (hk : 1 ≤ k) (pos d : Nat) :
    1 ≤ d → litEnd bytes pos (d + k) = (litEnd bytes pos d).bind (fun y => litEnd bytes y k) := by
  fun_induction litEnd bytes pos d <;> intro hd
  all_goals first
    | (rw [litEnd_ge _ (by omega)]; simp; done)
    | skip
  all_goals rw [litEnd] <;> simp_all +zetaDelta
  all_goals first
    | (intro h; omega)
    | (rw [Nat.add_right_comm]; assumption)
    | (rw [ite_eq_right (by omega)]
       first
         | (congr 1; omega)
         | (rename_i _ ih; rw [← ih (by omega)]; congr 1; omega))

/-- Decode a table entry: `0` is `none`, any other value `v` is `some v`. -/
def decEnd (v : Nat) : Option Nat := if v = 0 then none else some v

/-- Entry `j` of a packed table (task 13.52): the 32-bit little-endian word in bytes
`4j … 4j+3` of `a` (a missing byte reads as `0`). -/
def rd32 (a : ByteArray) (j : Nat) : Nat :=
  (a[4 * j]?.getD 0).toNat + 256 * ((a[4 * j + 1]?.getD 0).toNat +
    256 * ((a[4 * j + 2]?.getD 0).toNat + 256 * (a[4 * j + 3]?.getD 0).toNat))

/-- Append `v` (below `2³²`) as one 32-bit little-endian entry. -/
def wr32 (a : ByteArray) (v : Nat) : ByteArray :=
  (((a.push (UInt8.ofNat v)).push (UInt8.ofNat (v / 256))).push
    (UInt8.ofNat (v / 65536))).push (UInt8.ofNat (v / 16777216))

/-- A push keeps the bytes before it. -/
theorem getElem?_push_lt {a : ByteArray} {b : UInt8} {i : Nat} (h : i < a.size) :
    (a.push b)[i]? = a[i]? := by
  simp only [getElem?_def, ByteArray.size_push, h, Nat.lt_succ_of_lt h, dite_true,
    Option.some.injEq, ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
  exact Array.getElem_push_lt h

/-- A push puts its byte at the old size. -/
theorem getElem?_push_eq {a : ByteArray} {b : UInt8} {i : Nat} (h : i = a.size) :
    (a.push b)[i]? = some b := by
  subst h
  simp only [getElem?_def, ByteArray.size_push, Nat.lt_succ_self, dite_true,
    Option.some.injEq, ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
  exact Array.getElem_push_eq

/-- `wr32` adds four bytes. -/
theorem size_wr32 (a : ByteArray) (v : Nat) : (wr32 a v).size = a.size + 4 := by
  simp [wr32, ByteArray.size_push]

/-- `wr32` keeps the bytes before it. -/
theorem getElem?_wr32_lt (a : ByteArray) (v i : Nat) (h : i < a.size) :
    (wr32 a v)[i]? = a[i]? := by
  unfold wr32
  rw [getElem?_push_lt (by simp [ByteArray.size_push]; omega),
    getElem?_push_lt (by simp [ByteArray.size_push]; omega),
    getElem?_push_lt (by simp [ByteArray.size_push]; omega), getElem?_push_lt h]

/-- `wr32` keeps the entries before it. -/
theorem rd32_wr32_lt (a : ByteArray) (v j : Nat) (h : 4 * j + 3 < a.size) :
    rd32 (wr32 a v) j = rd32 a j := by
  simp only [rd32, getElem?_wr32_lt a v _ (show 4 * j < a.size by omega),
    getElem?_wr32_lt a v _ (show 4 * j + 1 < a.size by omega),
    getElem?_wr32_lt a v _ (show 4 * j + 2 < a.size by omega),
    getElem?_wr32_lt a v _ (show 4 * j + 3 < a.size by omega)]

/-- The entry `wr32` appends reads back as its value. -/
theorem rd32_wr32_eq (a : ByteArray) (v j : Nat) (h : a.size = 4 * j) (hv : v < 4294967296) :
    rd32 (wr32 a v) j = v := by
  unfold rd32 wr32
  rw [getElem?_push_lt (by simp [ByteArray.size_push]; omega),
    getElem?_push_lt (by simp [ByteArray.size_push]; omega),
    getElem?_push_lt (by simp [ByteArray.size_push]; omega),
    getElem?_push_eq (by omega),
    getElem?_push_lt (by simp [ByteArray.size_push]; omega),
    getElem?_push_lt (by simp [ByteArray.size_push]; omega),
    getElem?_push_eq (by simp [ByteArray.size_push]; omega),
    getElem?_push_lt (by simp [ByteArray.size_push]; omega),
    getElem?_push_eq (by simp [ByteArray.size_push]; omega),
    getElem?_push_eq (by simp [ByteArray.size_push]; omega)]
  simp only [Option.getD_some, UInt8.toNat_ofNat']
  omega

/-- The entry for position `y` of a packed table built from the end (entry `bytes.size - y`;
`0` if out of range). A position `y ≥ bytes.size` reads entry `0`, the one for `bytes.size`. -/
def litLook (bytes : ByteArray) (a : ByteArray) (y : Nat) : Nat :=
  if bytes.size - y < a.size / 4 then rd32 a (bytes.size - y) else 0

/-- The encoded `litEnd bytes x 1` from the entries of the positions after `x` (`litEntry_eq`):
one step of the scan, and for a nested `(` the end of the inner string, then the end from
there (`litEnd_add`). -/
def litEntry (bytes : ByteArray) (a : ByteArray) (x : Nat) : Nat :=
  if h : x < bytes.size then
    let b := bytes[x]
    if b == 92 then
      if h1 : x + 1 < bytes.size then litLook bytes a (escapeAt bytes (x + 1) bytes[x + 1]).2
      else 0
    else if b == 40 then
      let y := litLook bytes a (x + 1)
      if y = 0 then 0 else litLook bytes a y
    else if b == 41 then x + 1
    else if b == 13 then litLook bytes a (if bytes[x + 1]? == some 10 then x + 2 else x + 1)
    else litLook bytes a (x + 1)
  else 0

/-- Append the entries of positions `bytes.size - a.size / 4` downwards, `k` of them. -/
def litBuild (bytes : ByteArray) : Nat → ByteArray → ByteArray
  | 0, a => a
  | k + 1, a => litBuild bytes k (wr32 a (litEntry bytes a (bytes.size - a.size / 4)))

/-- The entries of `a` are the literal ends of the positions `bytes.size`, `bytes.size - 1`, …
(entry `j` is position `bytes.size - j`). -/
def LitInv (bytes : ByteArray) (a : ByteArray) : Prop :=
  a.size % 4 = 0 ∧ a.size / 4 ≤ bytes.size + 1 ∧
    ∀ (j : Nat), j < a.size / 4 → decEnd (rd32 a j) = litEnd bytes (bytes.size - j) 1

/-- A lookup at a position covered by the entries is the literal end there. -/
theorem litLook_eq {bytes : ByteArray} {a : ByteArray} (hinv : LitInv bytes a) (y : Nat)
    (hy : bytes.size < y + a.size / 4) : decEnd (litLook bytes a y) = litEnd bytes y 1 := by
  unfold litLook
  by_cases hys : y ≤ bytes.size
  · have hj : bytes.size - y < a.size / 4 := by omega
    rw [ite_eq_left_iff.mpr (fun hn => absurd hj hn), hinv.2.2 _ hj]
    congr 1; omega
  · rw [litEnd_ge _ (by omega)]
    split
    · rename_i hj
      rw [hinv.2.2 _ hj, litEnd_ge _ (by omega)]
    · simp [decEnd]

/-- A literal end lies after its start. -/
theorem litEnd_pos {bytes : ByteArray} {pos depth y : Nat} (h : litEnd bytes pos depth = some y) :
    pos < y := by
  have h2 := litStr_map_snd bytes pos depth []
  rw [h] at h2
  obtain ⟨⟨s, q⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact (litStr_bounds bytes pos depth [] s q hs).1

/-- A literal end lies within the input. -/
theorem litEnd_le {bytes : ByteArray} {pos depth y : Nat} (h : litEnd bytes pos depth = some y) :
    y ≤ bytes.size := by
  have h2 := litStr_map_snd bytes pos depth []
  rw [h] at h2
  obtain ⟨⟨s, q⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact (litStr_bounds bytes pos depth [] s q hs).2

/-- The encoding of `none`. -/
theorem decEnd_eq_none {v : Nat} : decEnd v = none ↔ v = 0 := by
  unfold decEnd; split <;> simp_all

/-- One table entry is the literal end at its position. -/
theorem litEntry_eq {bytes : ByteArray} {a : ByteArray} (hinv : LitInv bytes a) (x : Nat)
    (hx : x + a.size / 4 = bytes.size) : decEnd (litEntry bytes a x) = litEnd bytes x 1 := by
  have look : ∀ y, x < y → decEnd (litLook bytes a y) = litEnd bytes y 1 :=
    fun y hy => litLook_eq hinv y (by omega)
  unfold litEntry
  by_cases h : x < bytes.size
  · rw [dite_eq_left h, litEnd, dite_eq_left h]
    simp only
    by_cases h92 : bytes[x] = 92
    · simp only [h92, beq_self_eq_true, ite_true]
      by_cases h1 : x + 1 < bytes.size
      · rw [dite_eq_left h1, dite_eq_left h1]
        exact look _ (by have := lt_escapeAt bytes (x + 1) bytes[x + 1]; omega)
      · rw [dite_eq_right h1, dite_eq_right h1]; rfl
    by_cases h40 : bytes[x] = 40
    · simp only [h40, ite_true, show ((40 : UInt8) == 92) = false by decide, Bool.false_eq_true,
        ite_false, beq_self_eq_true]
      rw [litEnd_add bytes 1 (by omega) (x + 1) 1 (by omega)]
      have e1 := look (x + 1) (by omega)
      split
      · rename_i hz
        rw [hz] at e1
        rw [← e1]; rfl
      · rename_i hz
        have hs : litEnd bytes (x + 1) 1 = some (litLook bytes a (x + 1)) := by
          rw [← e1]; simp [decEnd, hz]
        rw [hs, Option.bind_some]
        exact look _ (by have := litEnd_pos hs; omega)
    by_cases h41 : bytes[x] = 41
    · simp only [h41, show ((41 : UInt8) == 92) = false by decide,
        show ((41 : UInt8) == 40) = false by decide, Bool.false_eq_true, ite_false,
        beq_self_eq_true, ite_true, Nat.le_refl]
      simp [decEnd]
    by_cases h13 : bytes[x] = 13
    · simp only [h13, show ((13 : UInt8) == 92) = false by decide,
        show ((13 : UInt8) == 40) = false by decide, show ((13 : UInt8) == 41) = false by decide,
        Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
      exact look _ (by split <;> omega)
    · have e92 : (bytes[x] == 92) = false := by simpa using h92
      have e40 : (bytes[x] == 40) = false := by simpa using h40
      have e41 : (bytes[x] == 41) = false := by simpa using h41
      have e13 : (bytes[x] == 13) = false := by simpa using h13
      simp only [e92, e40, e41, e13, Bool.false_eq_true, ite_false]
      exact look _ (by omega)
  · rw [dite_eq_right h, litEnd_ge _ (by omega)]; rfl

/-- An entry is at most the input size, so it fits in 32 bits when the input does. -/
theorem le_of_decEnd_eq {bytes : ByteArray} {v x : Nat} (h : decEnd v = litEnd bytes x 1) :
    v ≤ bytes.size := by
  unfold decEnd at h
  split at h
  · omega
  · exact litEnd_le h.symm

/-- The build loop keeps the invariant and appends `k` entries (`bytes.size + 1 < 2³²`: every
entry fits in 32 bits). -/
theorem litBuild_inv (bytes : ByteArray) (hsz : bytes.size < 4294967295) :
    ∀ (k : Nat) (a : ByteArray), LitInv bytes a → a.size / 4 + k ≤ bytes.size + 1 →
      LitInv bytes (litBuild bytes k a) ∧ (litBuild bytes k a).size = a.size + 4 * k
  | 0, a, h, _ => ⟨h, rfl⟩
  | k + 1, a, h, hk => by
    have he := litEntry_eq h (bytes.size - a.size / 4) (by omega)
    have hv := le_of_decEnd_eq he
    have hm := h.1
    have hp : LitInv bytes (wr32 a (litEntry bytes a (bytes.size - a.size / 4))) := by
      rw [LitInv, size_wr32]
      refine ⟨by omega, by omega, ?_⟩
      intro j hj
      by_cases hja : j < a.size / 4
      · rw [rd32_wr32_lt _ _ _ (by omega)]; exact h.2.2 j hja
      · have : j = a.size / 4 := by omega
        subst this
        rw [rd32_wr32_eq _ _ _ (by omega) (by omega)]; exact he
    have := litBuild_inv bytes hsz k _ hp (by rw [size_wr32]; omega)
    refine ⟨this.1, ?_⟩
    rw [litBuild, this.2, size_wr32]; omega

/-- A table of literal-string ends for `bytes`, packed in 32-bit words (task 13.52; four bytes
per input byte): entry `bytes.size - x` holds `litEnd bytes x 1` (encoded by `decEnd`) for every
`x ≤ bytes.size`. Built only when `bytes.size + 1 < 2³²`; a larger input (beyond every stream
limit) keeps an empty table and `LitTable.look` falls back to the scan. -/
structure LitTable (bytes : ByteArray) where
  /-- The packed entries, position `bytes.size` first. -/
  ends : ByteArray
  /-- One entry per position `0 … bytes.size`, each the literal end at its position. -/
  inv : bytes.size < 4294967295 → ends.size = 4 * (bytes.size + 1) ∧ LitInv bytes ends

/-- Build the table: one backward pass, `O(1)` per position, into a buffer allocated once. -/
def LitTable.build (bytes : ByteArray) : LitTable bytes :=
  if hsz : bytes.size < 4294967295 then
    let a0 := ByteArray.emptyWithCapacity (4 * (bytes.size + 1))
    have h0 : a0.size = 0 := rfl
    let h := litBuild_inv bytes hsz (bytes.size + 1) a0
      ⟨by rw [h0], by rw [h0]; omega, fun j hj => by rw [h0] at hj; omega⟩ (by rw [h0]; omega)
    ⟨litBuild bytes (bytes.size + 1) a0, fun _ => ⟨by rw [h.2, h0]; omega, h.1⟩⟩
  else ⟨ByteArray.empty, fun h => absurd h hsz⟩

/-- The table of `bytes`, built when first needed. -/
def LitTable.lazy (bytes : ByteArray) : Thunk (LitTable bytes) :=
  Thunk.mk fun _ => LitTable.build bytes

/-- The encoded literal end at `y`: a table lookup, or (input of `2³² - 1` bytes or more, never
built) the scan itself. -/
def LitTable.look {bytes : ByteArray} (t : LitTable bytes) (y : Nat) : Nat :=
  if bytes.size < 4294967295 then litLook bytes t.ends y else (litEnd bytes y 1).getD 0

/-- A table lookup is the literal end. -/
theorem LitTable.look_eq {bytes : ByteArray} (t : LitTable bytes) (y : Nat) :
    decEnd (t.look y) = litEnd bytes y 1 := by
  unfold LitTable.look
  split
  · rename_i hsz
    have hi := t.inv hsz
    exact litLook_eq hi.2 y (by rw [hi.1]; omega)
  · cases hl : litEnd bytes y 1 with
    | none => simp [decEnd]
    | some z =>
      have := litEnd_pos hl
      simp [decEnd, show z ≠ 0 by omega]

/-- `litEnd` with at most `fuel` steps (`none` also when the fuel runs out): the cheap probe that
lets `nextT` leave the table unbuilt for short strings. Its result never changes `nextT`'s. -/
def litEndF : Nat → ByteArray → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, bytes, pos, depth =>
    if h : pos < bytes.size then
      let b := bytes[pos]
      if b == 92 then
        if h1 : pos + 1 < bytes.size then
          litEndF f bytes (escapeAt bytes (pos + 1) bytes[pos + 1]).2 depth
        else none
      else if b == 40 then litEndF f bytes (pos + 1) (depth + 1)
      else if b == 41 then
        if depth ≤ 1 then some (pos + 1)
        else litEndF f bytes (pos + 1) (depth - 1)
      else if b == 13 then
        litEndF f bytes (if bytes[pos + 1]? == some 10 then pos + 2 else pos + 1) depth
      else litEndF f bytes (pos + 1) depth
    else none

/-- Steps of the probe before `nextT` consults the table. -/
def litProbe : Nat := 32

/-- **`next` with a literal-end table** (task 13.47). Equal to `next` (`nextT_eq`); a `(` whose
string the probe does not close is checked in the table (`tb` is forced then, once), and an
unterminated one is reported at once instead of being scanned to the end of the input. -/
def nextT (bytes : ByteArray) (tb : Thunk (LitTable bytes)) (pos : Nat) :
    Except LexError (Option (Token × Nat)) :=
  let p := skipWs bytes pos false
  if h : p < bytes.size then
    if bytes[p] == 40 && (litEndF litProbe bytes (p + 1) 1).isNone &&
        tb.get.look (p + 1) == 0 then
      .error { offset := p, kind := .unterminatedString }
    else tokenOf bytes p bytes[p]
  else .ok none

/-- **`nextT` is `next`**, whatever the (lazily built) table. -/
theorem nextT_eq (bytes : ByteArray) (tb : Thunk (LitTable bytes)) (pos : Nat) :
    nextT bytes tb pos = next bytes pos := by
  unfold nextT next tokenAt
  simp only
  split
  · rename_i h
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h40, -⟩, h0⟩ := hc
      have he := tb.get.look_eq (skipWs bytes pos false + 1)
      rw [h0] at he
      have hl : litStr bytes (skipWs bytes pos false + 1) 1 [] = none := by
        have := litStr_map_snd bytes (skipWs bytes pos false + 1) 1 []
        rw [← he] at this
        simpa [decEnd] using this
      rw [h40]
      simp [tokenOf, hl]
    · rfl
  · rfl

/-- `tokenAt` with the literal-end table (task 13.52; `nextT` without the whitespace skip): for
callers that lex at an exact position (the token after a stream's data). -/
def tokenAtT (bytes : ByteArray) (tb : Thunk (LitTable bytes)) (p : Nat) :
    Except LexError (Option (Token × Nat)) :=
  if h : p < bytes.size then
    if bytes[p] == 40 && (litEndF litProbe bytes (p + 1) 1).isNone &&
        tb.get.look (p + 1) == 0 then
      .error { offset := p, kind := .unterminatedString }
    else tokenOf bytes p bytes[p]
  else .ok none

/-- **`tokenAtT` is `tokenAt`**, whatever the table. -/
theorem tokenAtT_eq (bytes : ByteArray) (tb : Thunk (LitTable bytes)) (p : Nat) :
    tokenAtT bytes tb p = tokenAt bytes p := by
  unfold tokenAtT tokenAt
  split
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h40, -⟩, h0⟩ := hc
      have he := tb.get.look_eq (p + 1)
      rw [h0] at he
      have hl : litStr bytes (p + 1) 1 [] = none := by
        have := litStr_map_snd bytes (p + 1) 1 []
        rw [← he] at this
        simpa [decEnd] using this
      rw [h40]
      simp [tokenOf, hl]
    · rfl
  · rfl

/-- **`next` without the decoded copy of an unterminated string** (task 13.52). Equal to `next`
(`nextU_eq`); a `(` whose string the probe does not close is first checked with `litEnd`, which
scans like `litStr` but keeps no bytes, and an unterminated one is reported without building the
list of every byte up to the end of the input (three machine words per byte). A long string that
does close is scanned twice (once by `litEnd`, once by `litStr`). -/
def nextU (bytes : ByteArray) (pos : Nat) : Except LexError (Option (Token × Nat)) :=
  let p := skipWs bytes pos false
  if h : p < bytes.size then
    if bytes[p] == 40 && (litEndF litProbe bytes (p + 1) 1).isNone &&
        (litEnd bytes (p + 1) 1).isNone then
      .error { offset := p, kind := .unterminatedString }
    else tokenOf bytes p bytes[p]
  else .ok none

/-- **`nextU` is `next`.** -/
theorem nextU_eq (bytes : ByteArray) (pos : Nat) : nextU bytes pos = next bytes pos := by
  unfold nextU next tokenAt
  simp only
  split
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨h40, -⟩, h0⟩ := hc
      have hl : litStr bytes (skipWs bytes pos false + 1) 1 [] = none := by
        have := litStr_map_snd bytes (skipWs bytes pos false + 1) 1 []
        rw [h0] at this
        simpa using this
      rw [h40]
      simp [tokenOf, hl]
    · rfl
  · rfl

/-- `nextT` once `armed`, `nextU` (that is, `next`) before (`nextA_eq`). Callers arm it after
their first unterminated string (or failed step), so input without one never builds the table,
which takes four bytes per input byte (task 13.52; one machine word before). -/
def nextA (bytes : ByteArray) (tb : Thunk (LitTable bytes)) (armed : Bool) (pos : Nat) :
    Except LexError (Option (Token × Nat)) :=
  if armed then nextT bytes tb pos else nextU bytes pos

/-- `nextA` is `next`. -/
theorem nextA_eq (bytes : ByteArray) (tb : Thunk (LitTable bytes)) (armed : Bool) (pos : Nat) :
    nextA bytes tb armed pos = next bytes pos := by
  unfold nextA; split
  · exact nextT_eq bytes tb pos
  · exact nextU_eq bytes pos

/-- **`tokenAt` without the decoded copy of an unterminated string** (task 13.56; `nextU`
without the whitespace skip). Equal to `tokenAt` (`tokenAtU_eq`). -/
def tokenAtU (bytes : ByteArray) (p : Nat) : Except LexError (Option (Token × Nat)) :=
  if h : p < bytes.size then
    if bytes[p] == 40 && (litEndF litProbe bytes (p + 1) 1).isNone &&
        (litEnd bytes (p + 1) 1).isNone then
      .error { offset := p, kind := .unterminatedString }
    else tokenOf bytes p bytes[p]
  else .ok none

/-- **`tokenAtU` is `tokenAt`.** -/
theorem tokenAtU_eq (bytes : ByteArray) (p : Nat) : tokenAtU bytes p = tokenAt bytes p := by
  unfold tokenAtU tokenAt
  split
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨h40, -⟩, h0⟩ := hc
      have hl : litStr bytes (p + 1) 1 [] = none := by
        have := litStr_map_snd bytes (p + 1) 1 []
        rw [h0] at this
        simpa using this
      rw [h40]
      simp [tokenOf, hl]
    · rfl
  · rfl

/-! ## Every caller of `next` runs `nextU` (task 13.56)

Task 13.52 used `nextU` only where a caller resumes after a lexer error (`nextA` before arming).
Every other caller (the object parser, the content tokenizer, the object-stream header, the
`objects` view, `lexAll`) still ran `next`, which builds the decoded list of an unterminated
string's bytes, to the end of the input, before reporting it: about 25 bytes of heap per input
byte (a `List UInt8` cell each), 6.6 GB for one `(` followed by 256 MiB. The `@[csimp]` lemmas
below make the compiler run `nextU` for `next` and `tokenAtU` for `tokenAt` everywhere they are
compiled after this point (the definitions and every theorem about `next` and `tokenAt` are
unchanged; `csimp` acts on code only). `lexAll` is defined below them for that reason. -/

/-- The compiler runs `tokenAtU` for `tokenAt` (`tokenAtU_eq`). -/
@[csimp] theorem tokenAt_eq_tokenAtU : @tokenAt = @tokenAtU := by
  funext bytes p
  exact (tokenAtU_eq bytes p).symm

/-- The compiler runs `nextU` for `next` (`nextU_eq`). -/
@[csimp] theorem next_eq_nextU : @next = @nextU := by
  funext bytes pos
  exact (nextU_eq bytes pos).symm

/-! ## Whole-input lexing -/

/-- Lex the whole input with `next` from position `0` to the end (no stream data handling:
for content streams without inline images, and for tests). -/
def lexAll (bytes : ByteArray) : Except LexError (List Token) := go 0 []
where
  /-- Lex from `pos` onto the reversed accumulator `acc`. -/
  go (pos : Nat) (acc : List Token) : Except LexError (List Token) :=
    match _hn : next bytes pos with
    | .error e => .error e
    | .ok none => .ok acc.reverse
    | .ok (some (t, pos')) => go pos' (t :: acc)
  termination_by bytes.size - pos
  decreasing_by have := next_pos bytes pos t pos' _hn; omega

/-! ## Runs of malformed numbers (task 13.52)

A regular run that starts like a number but is not one (`++++…`, `1.2.3…`) is a `badNumber`
error at the run's first byte. A caller that resumes one byte later (`CMap.tokenizeAux`, the
`objects` view) reads the rest of the run again, and again: a run of `n` such bytes costs `n²`.
The next position whose suffix of the run *is* a token is a function of the run alone:
`badEnd bytes k` finds it in one backward pass over the run (`badLoop`, a three-flag summary
`NumSt` of the run's suffix), and `badEnd_bad` proves every position it skips a `badNumber` error
at that position, so a caller jumps there and charges one step per skipped position — the same
tokens and errors as the byte-by-byte loop. Task 13.61: a number run longer than `maxNumberLen`
is a `badNumber` too, so the summary also counts the suffix's length (`len`), and `badEnd` jumps
over a run of a million digits to its last `maxNumberLen` positions at once. -/

/-- What `parseNumber` needs of a sign-free byte list, computed from the right (`numSt`): all
bytes digits (`dig`); digits, one `.`, digits (`dot`); some digit (`has`); its length (`len`). -/
structure NumSt where
  /-- Every byte is a digit. -/
  dig : Bool
  /-- Digits, one `.`, digits. -/
  dot : Bool
  /-- Some byte is a digit. -/
  has : Bool
  /-- The number of bytes (task 13.61). -/
  len : Nat

/-- The summary of the empty list. -/
def NumSt.empty : NumSt := ⟨true, false, false, 0⟩

/-- The summary of `b :: l` from that of `l`. -/
def NumSt.step (b : UInt8) (s : NumSt) : NumSt :=
  ⟨isDigit b && s.dig, (isDigit b && s.dot) || (b == 46 && s.dig), isDigit b || s.has,
    s.len + 1⟩

/-- A summary of a well-formed number body. -/
def NumSt.ok (s : NumSt) : Bool := (s.dig || s.dot) && s.has

/-- The summary of a list. -/
def numSt (l : List UInt8) : NumSt := l.foldr NumSt.step NumSt.empty

/-- Whether the run `b :: l` (with `s = numSt l`) can be a token: a keyword of at most
`maxKeywordLen` bytes (task 13.64), or a number whose body (after an optional sign) is well
formed and which is at most `maxNumberLen` bytes long. `false` makes it a `badNumber`
(`classifyRun_of_headOk`). -/
def headOk (b : UInt8) (s : NumSt) : Bool :=
  if b == 43 || b == 45 then s.ok && decide (s.len < maxNumberLen)
  else if b == 46 || isDigit b then (NumSt.step b s).ok && decide (s.len < maxNumberLen)
  else decide (s.len < maxKeywordLen)

/-- `readDigits` counts and drops the leading digits. -/
theorem readDigits_snd : ∀ (l : List UInt8) (m n : Nat),
    (readDigits l m n).2 = (n + (l.takeWhile (isDigit ·)).length, l.dropWhile (isDigit ·))
  | [], _, _ => by simp [readDigits]
  | b :: r, m, n => by
    unfold readDigits
    by_cases h : isDigit b = true
    · simp only [h, ite_true, List.takeWhile_cons, List.dropWhile_cons, readDigits_snd r,
        List.length_cons]
      congr 1; omega
    · simp only [h, Bool.false_eq_true, ite_false, List.takeWhile_cons, List.dropWhile_cons]
      simp

/-- `dig` of the summary. -/
theorem numSt_dig (l : List UInt8) : (numSt l).dig = l.all (isDigit ·) := by
  induction l with
  | nil => rfl
  | cons b r ih => simp only [numSt, List.foldr_cons] at ih ⊢; simp [NumSt.step, ih]

/-- `has` of the summary. -/
theorem numSt_has (l : List UInt8) : (numSt l).has = l.any (isDigit ·) := by
  induction l with
  | nil => rfl
  | cons b r ih => simp only [numSt, List.foldr_cons] at ih ⊢; simp [NumSt.step, ih]

/-- `dot` of the summary: after the leading digits come `.` and only digits. -/
theorem numSt_dot (l : List UInt8) : (numSt l).dot =
    match l.dropWhile (isDigit ·) with
    | b :: r => b == 46 && r.all (isDigit ·)
    | [] => false := by
  induction l with
  | nil => rfl
  | cons b r ih =>
    have hd := numSt_dig r
    simp only [numSt, List.foldr_cons] at ih hd ⊢
    simp only [NumSt.step, List.dropWhile_cons]
    by_cases h : isDigit b = true
    · have h46 : (b == 46) = false := by
        simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
        apply beq_false_of_ne; intro e; subst e; simp at h
      simp only [h, Bool.true_and, h46, Bool.false_and, Bool.or_false, ite_true, ih]
    · simp only [h, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, hd]

/-- `dropWhile` empties exactly the lists of which every element passes. -/
theorem dropWhile_eq_nil_iff' {p : UInt8 → Bool} {l : List UInt8} :
    l.dropWhile p = [] ↔ l.all p = true := by
  induction l with
  | nil => simp
  | cons b r ih =>
    by_cases h : p b = true
    · simp [h, ih]
    · simp [h]

/-- A list with no digit among its leading digits has none of them. -/
theorem takeWhile_digit_nil {l : List UInt8} (h : l.any (isDigit ·) = false) :
    l.takeWhile (isDigit ·) = [] := by
  cases l with
  | nil => rfl
  | cons b r =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp [h.1]

/-- **A summary that is not `ok` is not a number** (after the sign). -/
theorem parseNumber_none {l : List UInt8} (h : (numSt (splitSign l).2).ok = false) :
    parseNumber l = none := by
  unfold parseNumber
  split
  · rfl
  rcases hs : splitSign l with ⟨neg, l1⟩
  rw [hs] at h
  simp only at h ⊢
  rcases hr : readDigits l1 0 0 with ⟨m1, n1, l2⟩
  have e1 := readDigits_snd l1 0 0
  rw [hr] at e1
  simp only [Prod.mk.injEq, Nat.zero_add] at e1
  obtain ⟨rfl, rfl⟩ := e1
  simp only [NumSt.ok, numSt_dig, numSt_has, numSt_dot, Bool.and_eq_false_iff,
    Bool.or_eq_false_iff] at h
  split
  · rename_i hd
    dsimp only at hd
    have hall : l1.all (isDigit ·) = true := dropWhile_eq_nil_iff'.mp hd
    have h' : l1.any (isDigit ·) = false := by
      rcases h with ⟨h, _⟩ | h
      · rw [hall] at h; cases h
      · exact h
    rw [takeWhile_digit_nil h']; rfl
  · rename_i b l3 hd
    dsimp only at hd
    simp only [hd] at h
    by_cases h46 : (b == 46) = true
    · simp only [h46, ite_true]
      rcases hr2 : readDigits l3 m1 0 with ⟨m2, n2, l4⟩
      have e2 := readDigits_snd l3 m1 0
      rw [hr2] at e2
      simp only [Prod.mk.injEq, Nat.zero_add] at e2
      obtain ⟨rfl, rfl⟩ := e2
      simp only
      by_cases he : (l3.dropWhile (isDigit ·)).isEmpty = true
      · have hall : l3.all (isDigit ·) = true :=
          dropWhile_eq_nil_iff'.mp (List.isEmpty_iff.mp he)
        rcases h with ⟨_, h⟩ | h
        · simp [h46, hall] at h
        · have h1 := takeWhile_digit_nil h
          have h3 : l3 = [] := by
            have hsplit := List.takeWhile_append_dropWhile (p := (isDigit ·)) (l := l1)
            rw [h1, hd, List.nil_append] at hsplit
            rw [← hsplit] at h
            simp only [List.any_cons, Bool.or_eq_false_iff] at h
            cases l3 with
            | nil => rfl
            | cons c r =>
              simp only [List.all_cons, Bool.and_eq_true] at hall
              simp [hall.1] at h
          subst h3
          simp [h1]
      · simp [he]
    · simp [h46]

/-- `len` of the summary is the length (task 13.61). -/
theorem numSt_len (l : List UInt8) : (numSt l).len = l.length := by
  induction l with
  | nil => rfl
  | cons b r ih => simp only [numSt, List.foldr_cons] at ih ⊢; simp [NumSt.step, ih]

/-- **`headOk` false is a `badNumber`.** -/
theorem classifyRun_of_headOk {b : UInt8} {l : List UInt8} (h : headOk b (numSt l) = false) :
    classifyRun (b :: l) = .error .badNumber := by
  unfold headOk at h
  by_cases hs : (b == 43 || b == 45) = true
  · simp only [hs, ↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt,
      numSt_len] at h
    have hp : parseNumber (b :: l) = none := by
      rcases h with h | h
      · apply parseNumber_none
        simp only [Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with rfl | rfl <;> simpa [splitSign] using h
      · exact parseNumber_long (by simp; omega)
    have hn : (b == 43 || b == 45 || b == 46 || isDigit b) = true := by
      simp only [Bool.or_eq_true] at hs ⊢; exact Or.inl (Or.inl hs)
    simp only [classifyRun, hn, ite_true, hp]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hd : (b == 46 || isDigit b) = true
    · simp only [hd, ↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt,
        numSt_len] at h
      have hp : parseNumber (b :: l) = none := by
        rcases h with h | h
        · apply parseNumber_none
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hs
          have h43 : (b == 43) = false := by simp [hs.1]
          have h45 : (b == 45) = false := by simp [hs.2]
          simpa [splitSign, h43, h45, numSt] using h
        · exact parseNumber_long (by simp; omega)
      have hn : (b == 43 || b == 45 || b == 46 || isDigit b) = true := by
        simp only [Bool.or_eq_true] at hd ⊢
        rcases hd with hd | hd
        · exact Or.inl (Or.inr hd)
        · exact Or.inr hd
      simp only [classifyRun, hn, ite_true, hp]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, Nat.not_lt,
        numSt_len] at h
      have hn : (b == 43 || b == 45 || b == 46 || isDigit b) = false := by
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hs hd
        simp [hs.1, hs.2, hd.1, hd.2]
      have hl : maxKeywordLen < (b :: l).length := by simp only [List.length_cons]; omega
      simp only [classifyRun, hn, Bool.false_eq_true, ↓reduceIte, hl]

/-- `next` at a regular byte reads the run there. -/
theorem next_of_regular {bytes : ByteArray} {p : Nat} (h : p < bytes.size)
    (hr : isRegular bytes[p] = true) :
    next bytes p = runToken p (runList bytes p, runEnd bytes p) := by
  have hw : isWhite bytes[p] = false := by
    simp only [isRegular, Bool.and_eq_true, Bool.not_eq_true'] at hr; exact hr.1
  have hd : isDelim bytes[p] = false := by
    simp only [isRegular, Bool.and_eq_true, Bool.not_eq_true'] at hr; exact hr.2
  simp only [isDelim, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h40, h41⟩, h60⟩, h62⟩, h91⟩, h93⟩, h123⟩, h125⟩, h47⟩, h37⟩ := hd
  have hs : skipWs bytes p false = p := by
    rw [skipWs, dite_eq_left h]
    simp [hw, h37]
  unfold next tokenAt
  rw [hs, dite_eq_left h]
  have hl : runList bytes p = bytes[p] :: runList bytes (p + 1) := by
    rw [runList, dite_eq_left h, ite_eq_left hr]
  have he : runEnd bytes p = runEnd bytes (p + 1) := by
    rw [runEnd, dite_eq_left h, ite_eq_left hr]
  rw [hl, he]
  simp [tokenOf, h40, h41, h60, h62, h91, h93, h123, h125, h47, readRun_eq]

/-- From position `k + n` down to `k`, the backward pass: `s` summarizes the run from `k + n`,
`best` is the least position seen so far whose run suffix is a token (else the run end). -/
def badLoop (bytes : ByteArray) (k : Nat) : Nat → NumSt → Nat → Nat
  | 0, _, best => best
  | n + 1, s, best =>
    let b := (bytes[k + n]?).getD 0
    badLoop bytes k n (NumSt.step b s) (if headOk b s then k + n else best)

/-- The first position `≥ k` of the regular run from `k` whose suffix of the run is a token,
or the run's end: every position before it is a `badNumber` error (`badEnd_bad`). Linear in
the run. -/
def badEnd (bytes : ByteArray) (k : Nat) : Nat :=
  let e := runEnd bytes k
  badLoop bytes k (e - k) NumSt.empty e

/-- The backward pass only skips `badNumber` errors. -/
theorem badLoop_bad (bytes : ByteArray) (k : Nat) :
    ∀ (n : Nat) (s : NumSt) (best : Nat), k + n ≤ runEnd bytes k →
      s = numSt (runList bytes (k + n)) →
      (∀ p, k + n ≤ p → p < best → next bytes p = .error ⟨p, .badNumber⟩) →
      ∀ p, k ≤ p → p < badLoop bytes k n s best → next bytes p = .error ⟨p, .badNumber⟩
  | 0, s, best, _, _, hb => fun p hp hlt => hb p (by omega) hlt
  | n + 1, s, best, hn, hs, hb => by
    obtain ⟨hq, hreg, hend, hl⟩ := runEnd_inside bytes k (k + n) (by omega) (by omega)
    have hget : (bytes[k + n]?).getD 0 = bytes[k + n] := by simp [hq]
    simp only [badLoop, hget]
    apply badLoop_bad bytes k n _ _ (by omega)
    · rw [hl, hs]; simp [numSt, Nat.add_assoc]
    · intro p hp hlt
      split at hlt
      · omega
      · rename_i hok
        by_cases hpq : p = k + n
        · subst hpq
          rw [next_of_regular hq hreg, hl]
          have hc : headOk bytes[k + n] (numSt (runList bytes (k + n + 1))) = false := by
            rw [← Nat.add_assoc] at hs; rw [← hs]; simpa using hok
          simp [runToken, classifyRun_of_headOk hc]
        · exact hb p (by omega) hlt

/-- **Every position `badEnd` skips is a `badNumber` error at that position.** -/
theorem badEnd_bad (bytes : ByteArray) (k p : Nat) (hk : k ≤ p) (hp : p < badEnd bytes k) :
    next bytes p = .error ⟨p, .badNumber⟩ := by
  have he := le_runEnd bytes k
  refine badLoop_bad bytes k (runEnd bytes k - k) NumSt.empty (runEnd bytes k) (by omega) ?_
    (fun p h1 h2 => by omega) p hk hp
  rw [show k + (runEnd bytes k - k) = runEnd bytes k by omega, runList_runEnd]; rfl

/-- At or past the end of input `next` is end of input. -/
theorem next_ge {bytes : ByteArray} {pos : Nat} (h : bytes.size ≤ pos) :
    next bytes pos = .ok none := by
  have hs : skipWs bytes pos false = pos := by
    rw [skipWs, dite_eq_right (show ¬ pos < bytes.size by omega)]
  unfold next tokenAt
  rw [hs, dite_eq_right (show ¬ pos < bytes.size by omega)]

/-! ## Bounds on lexed numbers (task 13.61)

Every number the lexer produces fits `maxNumberLen`: `parseNumber_bounds` for the run parser,
`next_bounds` / `tokenAt_bounds` for the tokenizer (and so for `nextT`, `nextU`, `nextA`,
`tokenAtT`, `tokenAtU`, which are equal to them). An integer has `|i| < 10 ^ maxNumberLen`; a
real has `scale ≤ maxNumberLen` and `|mantissa| < 10 ^ maxNumberLen`, so `10 ^ scale` and every
product of mantissas and powers of ten downstream stay below `10 ^ (2 * maxNumberLen)`. -/

/-- A token's number fits the lexer's bound (task 13.61): an integer has
`|i| < 10 ^ maxNumberLen`, a real `scale ≤ maxNumberLen` and `|mantissa| < 10 ^ maxNumberLen`;
every other token qualifies. -/
def NumBounded : Token → Prop
  | .int i => i.natAbs < 10 ^ maxNumberLen
  | .real d => d.scale ≤ maxNumberLen ∧ d.mantissa.natAbs < 10 ^ maxNumberLen
  | _ => True

/-- A digit byte's value is at most 9. -/
theorem digit_val_le : ∀ b : UInt8, isDigit b = true → (b - 48).toNat ≤ 9 := by
  decide

/-- `readDigits` extends `m` by `k` digits, `k` the length of the leading digit run: the value
is below `(m + 1) · 10 ^ k`. -/
theorem readDigits_lt : ∀ (l : List UInt8) (m n : Nat),
    (readDigits l m n).1 < (m + 1) * 10 ^ (l.takeWhile (isDigit ·)).length
  | [], m, n => by simp [readDigits]
  | b :: r, m, n => by
    unfold readDigits
    by_cases h : isDigit b = true
    · simp only [h, ite_true, List.takeWhile_cons, List.length_cons]
      have ih := readDigits_lt r (m * 10 + (b - 48).toNat) (n + 1)
      have hd := digit_val_le b h
      have hle : (m * 10 + (b - 48).toNat + 1) * 10 ^ (r.takeWhile (isDigit ·)).length ≤
          (m + 1) * 10 ^ ((r.takeWhile (isDigit ·)).length + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (10 ^ _) 10, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [h, Bool.false_eq_true, ite_false, List.takeWhile_cons]
      simp

/-- Removing the sign never lengthens the run. -/
theorem splitSign_length (l : List UInt8) : (splitSign l).2.length ≤ l.length := by
  unfold splitSign
  split
  · split
    · simp
    · split <;> simp
  · simp

/-- The magnitude of a signed natural number. -/
theorem applySign_natAbs (neg : Bool) (m : Nat) : (applySign neg m).natAbs = m := by
  unfold applySign
  split <;> simp

/-- The leading digits and the rest make up the list. -/
theorem takeWhile_dropWhile_length (l : List UInt8) :
    (l.takeWhile (isDigit ·)).length + (l.dropWhile (isDigit ·)).length = l.length := by
  rw [← List.length_append, List.takeWhile_append_dropWhile]

/-- **Every number `parseNumber` returns fits `maxNumberLen`** (task 13.61). -/
theorem parseNumber_bounds {l : List UInt8} {t : Token} (h : parseNumber l = some t) :
    NumBounded t := by
  unfold parseNumber at h
  split at h
  · cases h
  rename_i hlen
  have hsl := splitSign_length l
  rcases hs : splitSign l with ⟨neg, l1⟩
  rw [hs] at h hsl
  simp only at h hsl
  rcases hr : readDigits l1 0 0 with ⟨m1, n1, l2⟩
  rw [hr] at h
  have e1 := readDigits_snd l1 0 0
  have v1 := readDigits_lt l1 0 0
  rw [hr] at e1 v1
  simp only [Prod.mk.injEq, Nat.zero_add] at e1 v1
  obtain ⟨hn1, hl2⟩ := e1
  have hlen1 := takeWhile_dropWhile_length l1
  rw [← hn1, ← hl2] at hlen1
  rw [← hn1] at v1
  have hpow : ∀ {a b : Nat}, a ≤ b → 10 ^ a ≤ 10 ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  cases l2 with
  | nil =>
    simp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [NumBounded, applySign_natAbs]
      have := hpow (show n1 ≤ maxNumberLen by simp at hlen1; omega)
      omega
  | cons b l3 =>
    simp only at h
    split at h
    · rcases hr2 : readDigits l3 m1 0 with ⟨m2, n2, l4⟩
      rw [hr2] at h
      have e2 := readDigits_snd l3 m1 0
      have v2 := readDigits_lt l3 m1 0
      rw [hr2] at e2 v2
      simp only [Prod.mk.injEq, Nat.zero_add] at e2 v2
      obtain ⟨hn2, -⟩ := e2
      have hlen3 := takeWhile_dropWhile_length l3
      rw [← hn2] at hlen3 v2
      simp only at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        have hn := Decimal.normalize_le ⟨applySign neg m2, n2⟩
        simp only [applySign_natAbs] at hn
        simp only [List.length_cons] at hlen1
        have hsum : n1 + n2 ≤ maxNumberLen := by omega
        have hm2 : m2 < 10 ^ (n1 + n2) := by
          rw [Nat.pow_add]
          exact Nat.lt_of_lt_of_le v2 (Nat.mul_le_mul_right _ (by omega))
        have := hpow hsum
        simp only [NumBounded]
        omega
      · cases h
    · cases h

/-- Runs classify to bounded numbers. -/
theorem classifyRun_bounds {run : List UInt8} {t : Token} (h : classifyRun run = .ok t) :
    NumBounded t := by
  unfold classifyRun at h
  split at h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h
        subst h
        exact parseNumber_bounds ‹_›
      · cases h
    · split at h
      · cases h
      · simp only [Except.ok.injEq] at h
        subst h
        trivial
  · simp only [Except.ok.injEq] at h
    subst h
    trivial

/-- `tokenOf` returns bounded numbers. -/
theorem tokenOf_bounds {bytes : ByteArray} {p : Nat} {b : UInt8} {t : Token} {q : Nat}
    (h : tokenOf bytes p b = .ok (some (t, q))) : NumBounded t := by
  unfold tokenOf at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h
       trivial)
    | (unfold liftAt at h
       split at h
       · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         trivial
       · cases h)
    | (unfold runToken at h
       split at h
       split at h
       · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         exact classifyRun_bounds ‹_›
       · cases h)

/-- **Every number `tokenAt` returns fits `maxNumberLen`** (task 13.61). -/
theorem tokenAt_bounds {bytes : ByteArray} {p : Nat} {t : Token} {q : Nat}
    (h : tokenAt bytes p = .ok (some (t, q))) : NumBounded t := by
  unfold tokenAt at h
  split at h
  · exact tokenOf_bounds h
  · cases h

/-- **Every number `next` returns fits `maxNumberLen`** (task 13.61): an integer token has
`|i| < 10 ^ maxNumberLen`, a real token `scale ≤ maxNumberLen` and
`|mantissa| < 10 ^ maxNumberLen`. -/
theorem next_bounds {bytes : ByteArray} {pos : Nat} {t : Token} {q : Nat}
    (h : next bytes pos = .ok (some (t, q))) : NumBounded t :=
  tokenAt_bounds h

/-- The table lexer `nextT` returns bounded numbers (`nextT_eq`). -/
theorem nextT_bounds {bytes : ByteArray} {tb : Thunk (LitTable bytes)} {pos : Nat} {t : Token}
    {q : Nat} (h : nextT bytes tb pos = .ok (some (t, q))) : NumBounded t :=
  next_bounds (by rw [← nextT_eq bytes tb pos]; exact h)

/-- `nextA` (and so `nextU`) returns bounded numbers (`nextA_eq`). -/
theorem nextA_bounds {bytes : ByteArray} {tb : Thunk (LitTable bytes)} {armed : Bool} {pos : Nat}
    {t : Token} {q : Nat} (h : nextA bytes tb armed pos = .ok (some (t, q))) : NumBounded t :=
  next_bounds (by rw [← nextA_eq bytes tb armed pos]; exact h)

/-- `tokenAtT` returns bounded numbers (`tokenAtT_eq`). -/
theorem tokenAtT_bounds {bytes : ByteArray} {tb : Thunk (LitTable bytes)} {p : Nat} {t : Token}
    {q : Nat} (h : tokenAtT bytes tb p = .ok (some (t, q))) : NumBounded t :=
  tokenAt_bounds (by rw [← tokenAtT_eq bytes tb p]; exact h)

/-- Every token `lexAll` returns is bounded. -/
theorem lexAll_bounds {bytes : ByteArray} {ts : List Token} (h : lexAll bytes = .ok ts) :
    ∀ t ∈ ts, NumBounded t := by
  suffices H : ∀ pos acc, (∀ t ∈ acc, NumBounded t) → lexAll.go bytes pos acc = .ok ts →
      ∀ t ∈ ts, NumBounded t from H 0 [] (by simp) h
  intro pos acc hacc hgo
  induction pos, acc using lexAll.go.induct bytes with
  | case1 pos acc e he => rw [lexAll.go, he] at hgo; cases hgo
  | case2 pos acc hn =>
    rw [lexAll.go, hn] at hgo
    simp only [Except.ok.injEq] at hgo
    subst hgo
    intro t ht
    exact hacc t (List.mem_reverse.mp ht)
  | case3 pos acc t pos' hn ih =>
    rw [lexAll.go, hn] at hgo
    refine ih ?_ hgo
    intro t' ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact next_bounds hn
    · exact hacc t' ht'

/-! ## Bounds on lexed keywords and names (task 13.64)

Every keyword the lexer produces has at most `maxKeywordLen` bytes and every name at most
`maxNameLen` bytes (`LenBounded`; a name's decoded bytes are no more than its written ones,
`nameRun_length`), so one token's payload list is bounded whatever the input. -/

/-- What task 13.64 bounds: a keyword has at most `maxKeywordLen` bytes, a name at most
`maxNameLen` bytes; other tokens are unconstrained here. -/
def LenBounded : Token → Prop
  | .keyword k => k.length ≤ maxKeywordLen
  | .name n => n.bytes.length ≤ maxNameLen
  | _ => True

/-- Hex digits are regular bytes. -/
theorem isRegular_of_hexVal? : ∀ b : UInt8, (hexVal? b).isSome = true → isRegular b = true := by
  decide

/-- A byte read as a hex digit is in range and regular. -/
theorem regular_of_bind_hexVal? {bytes : ByteArray} {i : Nat} {v : UInt8}
    (h : (bytes[i]?).bind hexVal? = some v) : ∃ hi : i < bytes.size, isRegular bytes[i] = true := by
  have hi := lt_size_of_bind_eq_some h
  refine ⟨hi, isRegular_of_hexVal? _ ?_⟩
  rw [getElem?_pos bytes i hi] at h
  simp only [Option.bind_some] at h
  simp [h]

/-- One regular byte more of the run. -/
theorem runList_length_of_regular {bytes : ByteArray} {i : Nat} (hi : i < bytes.size)
    (hr : isRegular bytes[i] = true) :
    (runList bytes i).length = (runList bytes (i + 1)).length + 1 := by
  rw [runList, dite_eq_left hi, ite_eq_left hr]
  simp

/-- **A name's decoded bytes are no more than its written ones**: `nameRun` adds at most the
length of the regular run from `pos` to its accumulator. -/
theorem nameRun_length (bytes : ByteArray) (pos : Nat) (acc : List UInt8) (s : List UInt8)
    (q : Nat) (h : nameRun bytes pos acc = .ok (s, q)) :
    s.length ≤ acc.length + (runList bytes pos).length := by
  fun_induction nameRun bytes pos acc with
  | case1 pos acc hp bb hr =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  | case2 => simp at h
  | case3 pos acc hp bb hr h35 v1 v2 hv2 hv1 d hd ih =>
    have h1 := ih h
    obtain ⟨hi1, hr1⟩ := regular_of_bind_hexVal? hv1
    obtain ⟨hi2, hr2⟩ := regular_of_bind_hexVal? hv2
    have hr0 : isRegular bytes[pos] = true := by simpa [bb] using hr
    rw [runList_length_of_regular hp hr0, runList_length_of_regular hi1 hr1,
      runList_length_of_regular hi2 hr2]
    simp only [List.length_cons] at h1
    rw [show pos + 2 + 1 = pos + 3 by omega]
    omega
  | case4 => simp at h
  | case5 pos acc hp bb hr h35 ih =>
    have h1 := ih h
    have hr0 : isRegular bytes[pos] = true := by simpa [bb] using hr
    rw [runList_length_of_regular hp hr0]
    simp only [List.length_cons] at h1
    omega
  | case6 pos acc hp =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp

/-- `parseNumber` returns a number token. -/
theorem parseNumber_num {l : List UInt8} {t : Token} (h : parseNumber l = some t) :
    (∃ i, t = .int i) ∨ (∃ d, t = .real d) := by
  unfold parseNumber at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h
       subst h
       first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)

/-- Runs classify to keywords of at most `maxKeywordLen` bytes. -/
theorem classifyRun_len {run : List UInt8} {t : Token} (h : classifyRun run = .ok t) :
    LenBounded t := by
  unfold classifyRun at h
  split at h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h
        subst h
        rcases parseNumber_num ‹_› with ⟨i, rfl⟩ | ⟨d, rfl⟩ <;> trivial
      · cases h
    · split at h
      · cases h
      · simp only [Except.ok.injEq] at h
        subst h
        simp only [LenBounded]
        omega
  · simp only [Except.ok.injEq] at h
    subst h
    simp [LenBounded]

/-- **`tokenOf` returns bounded keywords and names** (task 13.64). -/
theorem tokenOf_len {bytes : ByteArray} {p : Nat} {b : UInt8} {t : Token} {q : Nat}
    (h : tokenOf bytes p b = .ok (some (t, q))) : LenBounded t := by
  unfold tokenOf at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h
       trivial)
    | (unfold liftAt at h
       split at h
       · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         trivial
       · cases h)
    | (unfold runToken at h
       split at h
       split at h
       · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         exact classifyRun_len ‹_›
       · cases h)
    | (rename_i hrf
       unfold liftAt at h
       split at h
       · rename_i s q' hx
         simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         have hl := nameRun_length _ _ _ _ _ hx
         rw [regularFor_eq] at hrf
         simp only [decide_eq_true_eq, Nat.not_le] at hrf
         simp only [LenBounded, List.length_nil, Nat.zero_add] at hl ⊢
         omega
       · cases h)

/-- **Every keyword `next` returns has at most `maxKeywordLen` bytes and every name at most
`maxNameLen` bytes** (task 13.64). -/
theorem next_len {bytes : ByteArray} {pos : Nat} {t : Token} {q : Nat}
    (h : next bytes pos = .ok (some (t, q))) : LenBounded t := by
  unfold next tokenAt at h
  split at h
  · exact tokenOf_len h
  · cases h

/-- Every token `lexAll` returns has bounded keywords and names (task 13.64). -/
theorem lexAll_len {bytes : ByteArray} {ts : List Token} (h : lexAll bytes = .ok ts) :
    ∀ t ∈ ts, LenBounded t := by
  suffices H : ∀ pos acc, (∀ t ∈ acc, LenBounded t) → lexAll.go bytes pos acc = .ok ts →
      ∀ t ∈ ts, LenBounded t from H 0 [] (by simp) h
  intro pos acc hacc hgo
  induction pos, acc using lexAll.go.induct bytes with
  | case1 pos acc e he => rw [lexAll.go, he] at hgo; cases hgo
  | case2 pos acc hn =>
    rw [lexAll.go, hn] at hgo
    simp only [Except.ok.injEq] at hgo
    subst hgo
    intro t ht
    exact hacc t (List.mem_reverse.mp ht)
  | case3 pos acc t pos' hn ih =>
    rw [lexAll.go, hn] at hgo
    refine ih ?_ hgo
    intro t' ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact next_len hn
    · exact hacc t' ht'

/-! ## Tests -/

section Tests

/-- Test helper: all tokens of a string, or `none` on error. -/
private def toks (s : String) : Option (List Token) :=
  match lexAll s.toUTF8 with
  | .ok ts => some ts
  | .error _ => none

/-- Test helper: the error of lexing a whole string, or `none` on success. -/
private def err (s : String) : Option LexError :=
  match lexAll s.toUTF8 with
  | .ok _ => none
  | .error e => some e

/-- Test helper: `next` on a string at a position, errors dropped. -/
private def nextS (s : String) (pos : Nat) : Option (Option (Token × Nat)) :=
  match next s.toUTF8 pos with
  | .ok r => some r
  | .error _ => none

/-- Test helper: bytes of a string. -/
private def bs (s : String) : List UInt8 := s.toUTF8.toList

-- Rule 2: delimiters
#guard toks "[ ] { } << >>" =
  some [.arrayOpen, .arrayClose, .braceOpen, .braceClose, .dictOpen, .dictClose]
#guard toks "[<<>>]" = some [.arrayOpen, .dictOpen, .dictClose, .arrayClose]
-- Rule 1: whitespace (incl. NUL) and comments
#guard toks "% c\r\n 1 %x\n2%end" = some [.int 1, .int 2]
#guard toks "\x00\t\n\x0c\r " = some []
#guard toks "" = some []
-- Rule 3: integers and reals
#guard toks "123 -17 +5 0 -0" = some [.int 123, .int (-17), .int 5, .int 0, .int 0]
#guard toks "-3.50 5. .5 -.002 0.0 +1.500" =
  some [.real ⟨-35, 1⟩, .real ⟨5, 0⟩, .real ⟨5, 1⟩, .real ⟨-2, 3⟩, .real ⟨0, 0⟩,
    .real ⟨15, 1⟩]
#guard err "--5" = some ⟨0, .badNumber⟩
#guard err "1 1.2.3" = some ⟨2, .badNumber⟩
#guard err "  +" = some ⟨2, .badNumber⟩
#guard err "." = some ⟨0, .badNumber⟩
#guard err "12a" = some ⟨0, .badNumber⟩
-- Rule 3: keywords
#guard toks "true obj R a+b" =
  some [.keyword (bs "true"), .keyword (bs "obj"), .keyword (bs "R"), .keyword (bs "a+b")]
#guard toks "1 0 R/x" = some [.int 1, .int 0, .keyword (bs "R"), .name ⟨bs "x"⟩]
-- Rule 4: literal strings
#guard toks "(a(b)c)" = some [.litString (bs "a(b)c").toByteArray]
#guard toks "(\\n\\r\\t\\b\\f\\(\\)\\\\)" = some [.litString [10, 13, 9, 8, 12, 40, 41, 92].toByteArray]
#guard toks "(\\101\\0053\\7\\777)" = some [.litString [65, 5, 51, 7, 255].toByteArray]
#guard toks "(a\\\r\nb\\\rc\\\nd\\q)" = some [.litString (bs "abcdq").toByteArray]
#guard toks "(a\r\nb\rc\nd)" = some [.litString (bs "a\nb\nc\nd").toByteArray]
#guard err "x (ab(c)" = some ⟨2, .unterminatedString⟩
#guard err "(a\\" = some ⟨0, .unterminatedString⟩
-- Rule 5: hex strings
#guard toks "<48 65\n6C6c6F>" = some [.hexString (bs "Hello").toByteArray]
#guard toks "<7> <>" = some [.hexString [0x70].toByteArray, .hexString [].toByteArray]
#guard err "<4g>" = some ⟨0, .badHexDigit⟩
#guard err "  <41" = some ⟨2, .unterminatedHexString⟩
-- Rule 6: names
#guard toks "/Type /A#42c /" = some [.name ⟨bs "Type"⟩, .name ⟨bs "ABc"⟩, .name ⟨[]⟩]
#guard toks "/a/b//" = some [.name ⟨bs "a"⟩, .name ⟨bs "b"⟩, .name ⟨[]⟩, .name ⟨[]⟩]
#guard err "/ok /a#4 " = some ⟨4, .badNameEscape⟩
#guard err "/a#zz" = some ⟨0, .badNameEscape⟩
#guard err "1 /a#00" = some ⟨2, .nulInName⟩
-- Rule 2/7: unexpected delimiters
#guard err ")" = some ⟨0, .unexpectedDelimiter⟩
#guard err "1 > 2" = some ⟨2, .unexpectedDelimiter⟩
-- Rule 7: positions
#guard nextS "  [1" 0 = some (some (.arrayOpen, 3))
#guard nextS "  [1" 3 = some (some (.int 1, 4))
#guard nextS "  [1" 4 = some none
#guard nextS "  [1" 9 = some none
#guard nextS "x <<" 1 = some (some (.dictOpen, 4))
#guard nextS "(a) " 0 = some (some (.litString (bs "a").toByteArray, 3))
#guard nextS "<41>x" 0 = some (some (.hexString [0x41].toByteArray, 4))
#guard nextS "/ab cd" 0 = some (some (.name ⟨bs "ab"⟩, 3))

-- Task 13.47: `nextT` (literal-end table) agrees with `next`
private def nextTS (s : String) (pos : Nat) : Bool :=
  let b := s.toUTF8
  let r1 := next b pos
  let r2 := nextT b (LitTable.lazy b) pos
  match r1, r2 with
  | .ok a, .ok c => a == c
  | .error e1, .error e2 => e1 == e2
  | _, _ => false
#guard ["((a)", "(a(b)", "x (ab(c)", "(a\\", "(\\(a\\)", "((((((((((((((((((((((((((((((((((((x)",
    "(\r\n)(", "(" ++ "abcdefghijklmnopqrstuvwxyz0123456789" ++ ")", ")(", "",
    "(" ++ "abcdefghijklmnopqrstuvwxyz0123456789", "(\\\n(\\101(" ].all fun s =>
  (List.range (s.utf8ByteSize + 2)).all (nextTS s)
#guard (List.range 5).map (rd32 (LitTable.build "((a)".toUTF8).ends) = [0, 4, 4, 0, 0]
#guard (List.range 4).map (rd32 (LitTable.build "(()".toUTF8).ends) = [0, 3, 0, 0]
#guard (LitTable.build "((a)".toUTF8).ends.size = 20

-- Task 13.52: `badEnd` skips exactly the `badNumber` positions of a run (the skipped ones by
-- `badEnd_bad`; here also that it stops at the first token, so a caller never re-reads a run)
private def badOk (s : String) : Bool :=
  let b := s.toUTF8
  (List.range (b.size + 1)).all fun k =>
    let g := badEnd b k
    let bad (p : Nat) : Bool := match next b p with
      | .error e => e == ⟨p, .badNumber⟩
      | .ok _ => false
    (List.range (g - k)).all (fun i => bad (k + i)) &&
      (g == runEnd b k || !(bad g))
#guard ["++5", "+++", "12a", "1.2.3", "--5", "+-+-1", "..5", "1..", "+.", "-.5x", "a+b",
    "++++ 1.2.3.4 ++5. +-.9 9.9.9a", "+5", "0.", ".", "+", "", "1e5", "++ ++"].all badOk
#guard badEnd "++5".toUTF8 0 = 1 && badEnd "+++".toUTF8 1 = 3 && badEnd "1.2.3".toUTF8 0 = 2
#guard badEnd "12a".toUTF8 0 = 2 && badEnd "x ++".toUTF8 2 = 4

-- Task 13.61: number tokens of at most `maxNumberLen` bytes; a longer one is a `badNumber`,
-- the same through `next`, `nextT` and the compiled `tokenOfF` path
private def sevens (n : Nat) : String := String.ofList (List.replicate n '7')
#guard toks (sevens 255) = some [.int (7 * (10 ^ 255 - 1) / 9 : Nat)]
#guard err (sevens 256) = some ⟨0, .badNumber⟩
#guard err ("1 +" ++ sevens 255) = some ⟨2, .badNumber⟩
#guard toks ("+" ++ sevens 254) = some [.int (7 * (10 ^ 254 - 1) / 9 : Nat)]
#guard toks ("0." ++ sevens 253) = some [.real ⟨(7 * (10 ^ 253 - 1) / 9 : Nat), 253⟩]
#guard err ("0." ++ sevens 254) = some ⟨0, .badNumber⟩
#guard toks ("-." ++ String.ofList (List.replicate 252 '0') ++ "1") = some [.real ⟨-1, 253⟩]
#guard err ("x " ++ sevens 300 ++ "a") = some ⟨2, .badNumber⟩
#guard err ("a" ++ sevens 300) = some ⟨0, .badNumber⟩
private def tokF (s : String) : Bool :=
  let b := s.toUTF8
  match tokenOfF b 0 55, runToken 0 (readRun b 1 [55]) with
  | .ok a, .ok c => a == c
  | .error e1, .error e2 => e1 == e2
  | _, _ => false
#guard [sevens 1, sevens 254, sevens 255, sevens 256, sevens 300, sevens 255 ++ "a",
  sevens 256 ++ " 1"].all tokF
#guard (match tokenOfF (sevens 256).toUTF8 0 55 with
  | .error e => e == ⟨0, .badNumber⟩
  | .ok _ => false)
#guard [sevens 255, sevens 256, sevens 300 ++ " 1", "(" ++ sevens 300, "1 " ++ sevens 256].all
  fun s => (List.range (s.utf8ByteSize + 2)).all (nextTS s)
-- `badEnd` jumps over the positions whose suffix of the run is too long
#guard badEnd (sevens 1000).toUTF8 0 = 1000 - maxNumberLen
#guard badEnd ("x " ++ sevens 300 ++ "a").toUTF8 2 = 2 + 300

-- Task 13.64: keywords of at most `maxKeywordLen` bytes and names whose run after `/` has at
-- most `maxNameLen` bytes; a longer one is a `badNumber` at its first byte, the same through
-- `next`, `nextT` and the compiled `tokenOfF` path
private def ks (n : Nat) : String := String.ofList (List.replicate n 'k')
#guard toks (ks 255) = some [.keyword (bs (ks 255))]
#guard err (ks 256) = some ⟨0, .badNumber⟩
#guard err ("1 " ++ ks 300 ++ " 2") = some ⟨2, .badNumber⟩
#guard toks ("/" ++ ks 255) = some [.name ⟨bs (ks 255)⟩]
#guard err ("/" ++ ks 256) = some ⟨0, .badNumber⟩
#guard err ("[ /" ++ ks 255 ++ "7") = some ⟨2, .badNumber⟩
-- the bound counts the written bytes: `#41` is three of them
#guard toks ("/" ++ String.join (List.replicate 85 "#41")) =
  some [.name ⟨List.replicate 85 65⟩]
#guard err ("/" ++ String.join (List.replicate 86 "#41")) = some ⟨0, .badNumber⟩
-- the length check comes before the escapes are decoded
#guard err ("/#zz" ++ ks 300) = some ⟨0, .badNumber⟩
#guard err ("/#zz" ++ ks 200) = some ⟨0, .badNameEscape⟩
private def tokK (s : String) : Bool :=
  let b := s.toUTF8
  match tokenOfF b 0 107, runToken 0 (readRun b 1 [107]) with
  | .ok a, .ok c => a == c
  | .error e1, .error e2 => e1 == e2
  | _, _ => false
#guard [ks 1, ks 254, ks 255, ks 256, ks 300, ks 255 ++ " a", ks 256 ++ " 1"].all tokK
#guard [ks 255, ks 256, ks 300 ++ " 1", "/" ++ ks 255, "/" ++ ks 256 ++ " 1", "1 /" ++ ks 300].all
  fun s => (List.range (s.utf8ByteSize + 2)).all (nextTS s)
-- `badEnd` jumps over the positions whose suffix of a keyword run is too long
#guard badEnd (ks 1000).toUTF8 0 = 1000 - maxKeywordLen
#guard badEnd ("/" ++ ks 1000).toUTF8 1 = 1 + 1000 - maxKeywordLen
#guard [ks 300, "/" ++ ks 300 ++ " x", ks 256 ++ sevens 10, sevens 10 ++ ks 300].all badOk
#guard [sevens 300, "+" ++ sevens 300, "1." ++ sevens 300 ++ ".", sevens 256 ++ "a"].all badOk

-- Task 13.67b: the packed, pre-sized string scanners (`tokenOfS`, the compiled path) against the
-- list scanners they are proved equal to (`litStr`, `hexStr`, run directly here: `tokenOf`
-- itself compiles to `tokenOfS`): escapes, nesting, CR LF, odd hex digit counts, unterminated
-- and bad input
private def litS (s : String) : Bool :=
  let b := s.toUTF8
  match tokenOfS b 0 40, litStr b 1 1 [] with
  | .ok (some (.litString x, q)), some (l, q') => x == l.toByteArray && q == q'
  | .error e, none => e == ⟨0, .unterminatedString⟩
  | _, _ => false
private def hexS (s : String) : Bool :=
  let b := s.toUTF8
  match tokenOfS b 0 60, hexStr b 1 none [] with
  | .ok (some (.hexString x, q)), .ok (l, q') => x == l.toByteArray && q == q'
  | .error e, .error k => e == ⟨0, k⟩
  | _, _ => false
#guard ["()", "(a)", "(a(b)c)", "(a\\)b)", "(\\n\\r\\t\\b\\f\\(\\)\\\\)", "(\\101\\0053\\7\\777)",
  "(a\\\r\nb\\\rc\\\nd\\q)", "(a\r\nb\rc\nd)", "(a\r", "(\r\n)", "((()))x", "(ab(c)", "(a\\",
  "(" ++ ks 1000 ++ ")", "(" ++ ks 1000].all litS
#guard ["<>", "<41>", "<7>", "<48 65\n6C6c6F>", "<901FA>", "<4g>", "<41", "<", "< 4 1 2 >x",
  "<" ++ sevens 1001 ++ ">", "<" ++ sevens 1000].all hexS
#guard (match tokenOfS "(ab\\051)".toUTF8 0 40 with
  | .ok (some (.litString x, 8)) => x.size == 3 && byteList x == [97, 98, 41]
  | _ => false)
#guard (match tokenOfS "<123>".toUTF8 0 60 with
  | .ok (some (.hexString x, 5)) => byteList x == [0x12, 0x30]
  | _ => false)

end Tests

end SafePdf.Core.Lex
