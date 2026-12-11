import SafePdf.Shell.Worker.Client
import SafePdf.Shell.Ffi.Flat
import SafePdf.Shell.Views.Signatures

/-!
# The signature badge and details for the C API (task 14.10b)

Plan.md §6 Phase 14 (task 14.10: "a toolbar/titlebar badge … and a details panel"), for the
macOS app; `docs/signatures.md` (trust model, "not verified"). Unverified shell code, but pure:
everything here is a total function from the worker's answer to `verifySigs` (task 14.9,
`Worker.SigOutcome` over `Protocol.WireVerdict`) to the **texts** the app shows and the flat
blob (`Flat.encode`) that `macos/safepdf_core.c` copies into `safepdf_sig_list`
(`macos/safepdf_core.h`). The projection to text is done here, in Lean, from the wire form and
the core's own texts (`WireVerdict.summaryText`, `headline`, `notes`, `fieldText`,
`WireTrailerChange.text`, `Warning.text`, and the inspector's per-check words of
`Views.Signatures`), so Swift only lays strings out.

**The badge** (`docBadge`): one class per signature (`classOf` its summary) and the worst over
all of them (`worst`, by `Badge.code`: valid < changed < signer not trusted < not verified <
invalid), computed over **every** verdict — the cap on the rows sent to C never hides one.

* no signature field (`verdicts []`): `none`, no badge (`docBadge_eq_none_iff`);
* `valid` only when **every** signature "covers the whole document" (`docBadge_valid`);
* "valid" with a document that differs from what was signed (objects or trailer entries changed,
  bytes after the signed revision not displayed, later revisions): `changed`, shown with the
  core's summary ("valid, 2 objects changed after signing");
* `notTrusted` ("signer not trusted"), `invalid`;
* `notVerified`: an `unsupported` summary (nothing was decided), a file that does not open
  strictly (`sigNotVerified`: no verdict at all, `docs/signatures.md` "Files without a
  verdict"), or a request that failed (the worker stopped, the deadline, anchors beyond the
  limits): **"not verified (why)"**, never a verdict and never "unsigned"
  (`docBadge_notVerified`, `docBadge_failed`).

**Anchors** arrive from C as raw buffers (the files the user chose: DER, or PEM with one or more
`CERTIFICATE` blocks); `anchorsOf` turns them into DER with the inspector's pure
`Views.Signatures.certsOfFile`. The time arrives as the bits of a signed 64-bit number of seconds
since the Unix epoch (`intOfBits`, the app's `Date()`): data, never a clock read here.

**Caps** (the blob C copies): at most `maxSigs` signatures with at most `maxLinesPerSig` detail
lines each, every string at most `maxTextBytes` UTF-8 bytes (`capText`); `total` says how many
signatures the document has.
-/

namespace SafePdf.Shell.Ffi.Sigs

open SafePdf SafePdf.Core
open SafePdf.Shell.Worker (SigOutcome Reply)
open SafePdf.Shell.Worker.Protocol (WireVerdict WireRange WireCoverage WireChain)

/-! ## The badge -/

/-- **The badge classes** (the C enum `safepdf_sig_badge`, in this order). -/
inductive Badge where
  /-- No signature field: no badge. -/
  | none
  /-- Every signature valid and covering the whole document. -/
  | valid
  /-- Valid, but the displayed document differs from the signed one. -/
  | changed
  /-- The cryptography holds, the chain reaches no anchor (or is not valid now). -/
  | notTrusted
  /-- Nothing was decided (unsupported, no verdict, the request failed). -/
  | notVerified
  /-- A check failed. -/
  | invalid
  deriving DecidableEq, Repr, Inhabited

/-- The C number of a class; also its severity (higher is worse). -/
def Badge.code : Badge → Nat
  | .none => 0 | .valid => 1 | .changed => 2 | .notTrusted => 3 | .notVerified => 4
  | .invalid => 5

/-- The worse of two classes (the first on a tie). -/
def Badge.worse (a b : Badge) : Badge := if b.code ≤ a.code then a else b

/-- **The class of a signature** from its summary. -/
def classOf : Sig.Verify.Summary → Badge
  | .validWhole => .valid
  | .validChanged _ | .validTrailer _ _ | .validUnshown _ => .changed
  | .notTrusted _ _ => .notTrusted
  | .unsupported _ => .notVerified
  | .invalid _ => .invalid

/-- The worst class of a list (`none` for the empty list). -/
def worst (bs : List Badge) : Badge := bs.foldl Badge.worse .none

/-- **The document's badge** for the outcome of a verification. -/
def docBadge : SigOutcome → Badge
  | .verdicts vs => worst (vs.map fun v => classOf v.summary)
  | .notVerified _ => .notVerified
  | .failed _ => .notVerified

/-- The fold keeps a class at least as bad as its start and as every element. -/
theorem code_foldl_worse (bs : List Badge) (acc : Badge) :
    acc.code ≤ (bs.foldl Badge.worse acc).code ∧
      ∀ b ∈ bs, b.code ≤ (bs.foldl Badge.worse acc).code := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (acc.worse b)
    have hw : acc.code ≤ (acc.worse b).code ∧ b.code ≤ (acc.worse b).code := by
      unfold Badge.worse
      split <;> omega
    refine ⟨Nat.le_trans hw.1 h1, ?_⟩
    rintro c (rfl | hc)
    · exact Nat.le_trans hw.2 h1
    · exact h2 c hc

/-- The fold's result is the start or one of the elements. -/
theorem foldl_worse_mem (bs : List Badge) (acc : Badge) :
    bs.foldl Badge.worse acc = acc ∨ bs.foldl Badge.worse acc ∈ bs := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (acc.worse b) with h | h
    · rw [h]
      unfold Badge.worse
      split
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)

/-- A signature's class is never `none`. -/
theorem classOf_ne_none (s : Sig.Verify.Summary) : classOf s ≠ .none := by
  cases s <;> simp [classOf]

/-- A signature's class is `valid` only for "covers the whole document". -/
theorem classOf_valid {s : Sig.Verify.Summary} (h : classOf s = .valid) : s = .validWhole := by
  cases s <;> simp_all [classOf]

/-- **The badge says "valid" only when every signature covers the whole document** (each
verdict's summary is `validWhole`; with `WireVerdict.ofVerdict_valid` every check of each then
passed and its chain is trusted). -/
theorem docBadge_valid {vs : List WireVerdict} (h : docBadge (.verdicts vs) = .valid) :
    ∀ v ∈ vs, v.summary = .validWhole := by
  intro v hv
  have hle := (code_foldl_worse (vs.map fun v => classOf v.summary) .none).2 (classOf v.summary)
    (List.mem_map.2 ⟨v, hv, rfl⟩)
  simp only [docBadge, worst] at h
  rw [h] at hle
  apply classOf_valid
  have hn := classOf_ne_none v.summary
  revert hle hn
  cases classOf v.summary <;> simp [Badge.code]

/-- **No badge exactly when the document has no signature field** (an outcome without a
verdict always shows one: "not verified"). -/
theorem docBadge_eq_none_iff (o : SigOutcome) : docBadge o = .none ↔ o = .verdicts [] := by
  constructor
  · intro h
    match o, h with
    | .verdicts [], _ => rfl
    | .verdicts (v :: vs), h =>
      exfalso
      have hle := (code_foldl_worse ((v :: vs).map fun v => classOf v.summary) .none).2
        (classOf v.summary) (by simp)
      simp only [docBadge, worst] at h
      rw [h] at hle
      have hn := classOf_ne_none v.summary
      revert hle hn
      cases classOf v.summary <;> simp [Badge.code]
    | .notVerified _, h => simp [docBadge] at h
    | .failed _, h => simp [docBadge] at h
  · rintro rfl
    rfl

/-- A file without a verdict (it does not open strictly) shows "not verified". -/
theorem docBadge_notVerified (w : String) : docBadge (.notVerified w) = .notVerified := rfl

/-- A failed request (the worker stopped, the deadline, anchors beyond the limits) shows
"not verified". -/
theorem docBadge_failed (w : String) : docBadge (.failed w) = .notVerified := rfl

/-- The badge of a verdict list is the class of one of its signatures (so it never claims more
than some signature's own summary), or `none` for no signature. -/
theorem docBadge_mem (vs : List WireVerdict) :
    docBadge (.verdicts vs) = .none ∨ ∃ v ∈ vs, docBadge (.verdicts vs) = classOf v.summary := by
  rcases foldl_worse_mem (vs.map fun v => classOf v.summary) .none with h | h
  · exact Or.inl h
  · obtain ⟨v, hv, he⟩ := List.mem_map.1 h
    exact Or.inr ⟨v, hv, he.symm⟩

#guard docBadge (.verdicts []) == .none
#guard docBadge (.notVerified "x") == .notVerified

/-! ## Caps and texts -/

/-- At most this many signatures cross to C (`total` gives the document's count). -/
def maxSigs : Nat := 64

/-- At most this many detail lines per signature. -/
def maxLinesPerSig : Nat := 128

/-- At most this many UTF-8 bytes per string (longer ones are cut and end in `…`). -/
def maxTextBytes : Nat := 2048

/-- A string within `maxTextBytes` bytes: unchanged when it fits, else its first
`maxTextBytes / 4 - 1` characters and `…` (at most `maxTextBytes` bytes either way). -/
def capText (s : String) : String :=
  if s.utf8ByteSize ≤ maxTextBytes then s
  else String.ofList (s.toList.take (maxTextBytes / 4 - 1)) ++ "…"

#guard capText "short" == "short"
#guard (capText (String.ofList (List.replicate 5000 'x'))).utf8ByteSize ≤ maxTextBytes

/-- The one-signature wording of a class (`changed` uses the signature's summary). -/
def oneText (v : WireVerdict) : Badge → String
  | .none => ""
  | .valid => "signature valid"
  | .changed => v.summaryText
  | .notTrusted => "signer not trusted"
  | .notVerified => "signature not verified"
  | .invalid => "signature invalid"

/-- The first verdict whose class is `b` (the one the badge names). -/
def firstOf (vs : List WireVerdict) (b : Badge) : Option WireVerdict :=
  vs.find? fun v => classOf v.summary == b

/-- **The badge's text**: empty without signatures; for one signature its class in words
(`changed`: the core's summary, "valid, 2 objects changed after signing"); for several, their
number and the worst one's words ("2 signatures: signer not trusted"); without a verdict
"signatures not verified". -/
def badgeText (o : SigOutcome) : String :=
  match o with
  | .verdicts [] => ""
  | .verdicts vs@(v :: _) =>
    let b := docBadge o
    let w := (firstOf vs b).getD v
    match vs.length, b with
    | 1, _ => oneText w b
    | n, .valid => s!"{n} signatures valid"
    | n, _ => s!"{n} signatures: {oneText w b}"
  | .notVerified _ | .failed _ => "signatures not verified"

/-- Why there is no verdict (`""` when there are verdicts). -/
def whyOf : SigOutcome → String
  | .verdicts _ => ""
  | .notVerified w | .failed w => w

/-- The field's name as shown (`(no name)` without `/T`). -/
def fieldShown (v : WireVerdict) : String := v.fieldText.getD "(no name)"

/-- The signer as shown: the common name of the chain's first certificate, else the rendered
subject, else `""`. -/
def signerShown (v : WireVerdict) : String := (v.signerName.orElse fun _ => v.signer).getD ""

/-- **The badge's tooltip and the panel's first line**: without a verdict
"not verified (why)"; else one line per signature, `field: headline`. -/
def detailText (o : SigOutcome) : String :=
  match o with
  | .verdicts vs => "\n".intercalate (vs.map fun v => s!"{fieldShown v}: {v.headline}")
  | .notVerified w | .failed w => s!"not verified ({w})"

#guard detailText (.failed "the document took too long") ==
  "not verified (the document took too long)"
#guard badgeText (.notVerified "x") == "signatures not verified"

/-- Two decimal digits of `s` at `i`, as a number. -/
def digits (s : List Char) (i n : Nat) : Option Nat :=
  ((s.drop i).take n).foldl (fun acc c =>
    acc.bind fun a => if c.isDigit then some (a * 10 + (c.toNat - '0'.toNat)) else none) (some 0)

/-- A claimed signing time made readable: UTCTime `YYMMDDHHMMSSZ` (years 50–99 are 19YY, RFC
5280) or GeneralizedTime `YYYYMMDDHHMMSSZ` as `YYYY-MM-DD HH:MM:SS UTC`; any other shape as
received. -/
def timeShown (t : Sig.Cms.SigningTime) : String :=
  let cs := t.text.toList
  let pad (n : Nat) : String := if n < 10 then s!"0{n}" else toString n
  let fmt (y : Nat) (k : Nat) : Option String := do
    let mo ← digits cs k 2
    let d ← digits cs (k + 2) 2
    let h ← digits cs (k + 4) 2
    let mi ← digits cs (k + 6) 2
    let se ← digits cs (k + 8) 2
    pure s!"{y}-{pad mo}-{pad d} {pad h}:{pad mi}:{pad se} UTC"
  let r : Option String :=
    if t.generalized then
      if cs.length == 15 && cs.getLast? == some 'Z' then (digits cs 0 4).bind (fmt · 4) else none
    else if cs.length == 13 && cs.getLast? == some 'Z' then
      (digits cs 0 2).bind fun yy => fmt (if yy ≥ 50 then 1900 + yy else 2000 + yy) 2
    else none
  r.getD t.text

#guard timeShown ⟨false, "261211203523Z"⟩ == "2026-12-11 20:35:23 UTC"
#guard timeShown ⟨true, "20261211203523Z"⟩ == "2026-12-11 20:35:23 UTC"
#guard timeShown ⟨false, "991231235959Z"⟩ == "1999-12-31 23:59:59 UTC"
#guard timeShown ⟨false, "bogus"⟩ == "bogus"

/-- The ByteRange check in words (`ok [0 a b c]`, or the flaw's tag and detail). -/
def rangeShown : WireRange → String
  | .ok a b c => s!"ok [0 {a} {b} {c}]"
  | .bad t d => if d.isEmpty then s!"bad ({t})" else s!"bad ({t}: {d})"

/-- The coverage in words (revisions, the objects changed after signing). -/
def coverageShown : WireCoverage → String
  | .ok k n ch => s!"revisions {k} of {n}; changed after signing: {Views.Signatures.changesText ch}"
  | .bad t d => if d.isEmpty then s!"bad ({t})" else s!"bad ({t}: {d})"
  | .notChecked => "not checked"

/-- The bytes after the covered end that no displayed revision accounts for (tasks 14.19,
14.20; only when every revision is covered, as the inspector's coverage line). -/
def unshownBytes (v : WireVerdict) : Option Nat :=
  match v.coverage with
  | .ok k n _ => if k == n && v.trailing != 0 then some v.trailing else none
  | _ => none

/-- The chain in words: status and reason, or none. -/
def chainShown : Option WireChain → String
  | some c => s!"{Views.Signatures.chainStatusText c.status} ({c.reason})"
  | none => "none (no signer certificate)"

/-- **The detail lines of one signature** (label, value): field, page, SubFilter, signer, the
claimed signing times (marked unverified), coverage with trailer changes and undisplayed bytes,
the per-check results, the chain and its path (signer first), revocation (never checked), the
warnings and the notes every verdict carries. -/
def lines (v : WireVerdict) : List (String × String) :=
  [("field", fieldShown v),
   ("page", match v.page with | some p => toString (p + 1) | none => "-"),
   ("SubFilter", v.subFilter.getD "-"),
   ("signer", (v.signer.getD "-"))] ++
  (match v.signingTime with
   | some t => [("signing time", s!"{timeShown t} (claimed by the signer, not verified)")]
   | none => []) ++
  (match v.dictTimeText with
   | some t => [("/M", s!"{t} (claimed by the signer, not verified)")]
   | none => []) ++
  [("coverage", coverageShown v.coverage)] ++
  v.trailerChanges.map (fun c => ("changed", c.text)) ++
  (match unshownBytes v with
   | some n => [("not displayed", s!"{n} bytes after the signed revision are not displayed")]
   | none => []) ++
  [("byte range", rangeShown v.byteRange),
   ("container", Views.Signatures.cmsText v.cms),
   ("digest", Views.Signatures.digestText v.digest),
   ("signature", Views.Signatures.signatureText v.signature),
   ("ESS", Views.Signatures.essText v.ess),
   ("key", Views.Signatures.keyText v.keyMatch),
   ("chain", chainShown v.chain)] ++
  ((v.chain.map (·.path)).getD []).map (fun s => ("path", s)) ++
  [("revocation", "not checked")] ++
  v.warnings.map (fun w => ("warning", w.text)) ++
  (v.notes.filter (· != "revocation not checked")).map (fun n => ("note", n))

/-! ## The blob -/

/-- The state number: 0 verdicts, 1 no verdict (the file does not open strictly), 2 the request
failed. -/
def stateCode : SigOutcome → Nat
  | .verdicts _ => 0
  | .notVerified _ => 1
  | .failed _ => 2

open Flat (Field Table) in
/-- **The blob of an outcome** (`Flat.encode`, three tables), read by `build_sigs` in
`macos/safepdf_core.c`:

* table 0, one row: state (`stateCode`), badge (`Badge.code`), the number of signatures in the
  document, the badge text, why there is no verdict, the detail text (`detailText`);
* table 1, one row per signature (at most `maxSigs`): class, has-page, page (0-based), field,
  signer (`signerShown`), summary, headline, index of its first line in table 2, number of its
  lines (at most `maxLinesPerSig`), the claimed signing time (`""` when none);
* table 2, the detail lines (label, value).

Every string through `capText`. -/
def blob (o : SigOutcome) : ByteArray :=
  let vs := match o with
    | .verdicts vs => vs
    | _ => []
  let shown := vs.take maxSigs
  let (rows, ls) := shown.foldl (fun (acc : Array (Array Field) × Array (Array Field)) v =>
    let l := (lines v).take maxLinesPerSig
    let row : Array Field :=
      #[.u (classOf v.summary).code, .u (if v.page.isSome then 1 else 0), .u (v.page.getD 0),
        .s (capText (fieldShown v)), .s (capText (signerShown v)), .s (capText v.summaryText),
        .s (capText v.headline), .u acc.2.size, .u l.length,
        .s (capText ((v.signingTime.map timeShown).getD ""))]
    (acc.1.push row, l.foldl (fun a (k, x) => a.push #[.s (capText k), .s (capText x)]) acc.2))
    (#[], #[])
  Flat.encode
    [{ cols := 6, rows := #[#[.u (stateCode o), .u (docBadge o).code, .u vs.length,
        .s (capText (badgeText o)), .s (capText (whyOf o)), .s (capText (detailText o))]] },
     { cols := 10, rows }, { cols := 2, rows := ls }]

-- No verdict: one header row, no signatures, no lines.
#guard let b := blob (.notVerified "no xref")
  Flat.getU64 b 0 == 3 && Flat.getU64 b 8 == 1 && Flat.getU64 b 16 == 6 &&
  Flat.getU64 b 24 == 1 && Flat.getU64 b 32 == 4 && Flat.getU64 b 40 == 0

/-- **The blob of a `verifySigs` reply** (`none`: cancelled, the document was closed): the
verdicts, "not verified" with the core's reason, or the failure's text (the deadline, a stopped
worker, another answer) — a failure is a "not verified" outcome, never an earlier verdict. -/
def replyBlob (deadlineMs : Nat) : Reply → Option ByteArray
  | .cancelled => none
  | r => some (blob (SigOutcome.ofReply deadlineMs r))

#guard (replyBlob 3000 .cancelled).isNone
#guard (replyBlob 3000 (.failed .timeout)).map (fun b => Flat.getU64 b 24) == some 2

/-! ## The request's data -/

/-- The anchors' raw buffers from C: their number, then each one's length and bytes (all
numbers 64-bit little-endian, `Flat.getU64`). `none` when malformed or when a buffer would run
past the end. At most `maxBuffers` buffers. -/
def decodeAnchors (b : ByteArray) : Option (List ByteArray) := Id.run do
  let n := Flat.getU64 b 0
  if n > maxBuffers || b.size < 8 then return none
  let mut p := 8
  let mut out : Array ByteArray := #[]
  for _ in [0:n] do
    if p + 8 > b.size then return none
    let len := Flat.getU64 b p
    p := p + 8
    if len > b.size - p then return none
    out := out.push (b.extract p (p + len))
    p := p + len
  return if p == b.size then some out.toList else none
where
  /-- The most buffers a request can carry (`Limits.maxSigAnchors` certificates are refused
  later anyway, after PEM files are split). -/
  maxBuffers : Nat := 4096

#guard decodeAnchors (Flat.putU64 .empty 0) == some []
#guard (decodeAnchors ((Flat.putU64 (Flat.putU64 .empty 1) 2) ++ ByteArray.mk #[7, 8])).map
  (·.map (·.toList)) == some [[7, 8]]
#guard decodeAnchors ((Flat.putU64 (Flat.putU64 .empty 1) 3) ++ ByteArray.mk #[7, 8]) == none
#guard decodeAnchors .empty == none

/-- **The trust anchors** of the buffers: every `CERTIFICATE` block of a PEM buffer, or the
buffer itself (DER) (`Views.Signatures.certsOfFile`, pure). -/
def anchorsOf (bufs : List ByteArray) : List ByteArray :=
  bufs.flatMap Views.Signatures.certsOfFile

/-- A signed 64-bit number from its bits (two's complement). -/
def intOfBits (n : Nat) : Int :=
  if n < 2 ^ 63 then n else (n : Int) - 2 ^ 64

#guard intOfBits 5 == 5
#guard intOfBits (2 ^ 64 - 1) == -1
#guard intOfBits (2 ^ 63) == -(2 ^ 63)

end SafePdf.Shell.Ffi.Sigs
