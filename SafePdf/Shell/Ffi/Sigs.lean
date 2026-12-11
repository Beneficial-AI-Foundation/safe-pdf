import SafePdf.Shell.Worker.Client
import SafePdf.Shell.Ffi.Flat
import SafePdf.Shell.Views.Signatures
import SafePdf.Shell.SigBadge
import SafePdf.Shell.App.Sigs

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

**The badge** (`docBadge`): the badge rule both shells share (`SigBadge`, task 14.21): one
class per signature (`classOf` its summary) and the worst over all of them (by `Badge.code`,
the shared ranking: valid < changed < unsupported < signer not trusted < not verified <
invalid; `docBadge_eq_worst`), computed over **every** verdict — the cap on the rows sent to C
never hides one. The Tk bar shows the same class on the same answer (`shells_agree`); only the
words differ (short words here, the full headline there).

* no signature field (`verdicts []`): `none`, no badge (`docBadge_eq_none_iff`);
* `valid` only when **every** signature "covers the whole document" (`docBadge_valid`);
* "valid" with a document that differs from what was signed (objects or trailer entries changed,
  bytes after the signed revision not displayed, later revisions): `changed`, shown with the
  core's summary ("valid, 2 objects changed after signing");
* `unsupported` ("signature unsupported"; the details carry the core's `unsupported: …`
  headline), `notTrusted` ("signer not trusted"), `invalid`;
* `notVerified`: a file that does not open strictly (`sigNotVerified`: no verdict at all, `docs/signatures.md` "Files without a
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

/-- **The badge classes** (the C enum `safepdf_sig_badge`, in this order): no badge, then the
classes of the shared rule `SigBadge.Class` in rank order (task 14.21). -/
inductive Badge where
  /-- No signature field: no badge. -/
  | none
  /-- Every signature valid and covering the whole document. -/
  | valid
  /-- Valid, but the displayed document differs from the signed one. -/
  | changed
  /-- A format, algorithm or limit this verifier does not check ("unsupported: …"). -/
  | unsupported
  /-- The cryptography holds, the chain reaches no anchor (or is not valid now). -/
  | notTrusted
  /-- No verdict (the file does not open strictly, the request failed). -/
  | notVerified
  /-- A check failed. -/
  | invalid
  deriving DecidableEq, Repr, Inhabited

/-- The C number of a class; also its severity (higher is worse; `SigBadge.Class.rank` + 1,
`code_ofClass`). -/
def Badge.code : Badge → Nat
  | .none => 0 | .valid => 1 | .changed => 2 | .unsupported => 3 | .notTrusted => 4
  | .notVerified => 5 | .invalid => 6

/-- The badge of a class of the shared rule. -/
def Badge.ofClass : SigBadge.Class → Badge
  | .valid => .valid | .changed => .changed | .unsupported => .unsupported
  | .notTrusted => .notTrusted | .notVerified => .notVerified | .invalid => .invalid

/-- The badge of an optional class (`none`: no badge). -/
def Badge.ofOption : Option SigBadge.Class → Badge
  | some c => .ofClass c
  | Option.none => .none

/-- The class of a badge (`none` for no badge). -/
def Badge.toClass? : Badge → Option SigBadge.Class
  | .none => Option.none | .valid => some .valid | .changed => some .changed
  | .unsupported => some .unsupported | .notTrusted => some .notTrusted
  | .notVerified => some .notVerified | .invalid => some .invalid

/-- The C number of a class is its rank plus one (so the codes order the classes as the shared
ranking does). -/
theorem code_ofClass (c : SigBadge.Class) : (Badge.ofClass c).code = c.rank + 1 := by
  cases c <;> rfl

/-- `toClass?` undoes `ofOption`. -/
theorem toClass?_ofOption (c : Option SigBadge.Class) : (Badge.ofOption c).toClass? = c := by
  rcases c with _ | c
  · rfl
  · cases c <;> rfl

/-- The worse of two classes (the first on a tie). -/
def Badge.worse (a b : Badge) : Badge := if b.code ≤ a.code then a else b

/-- **The class of a signature** from its summary (`SigBadge.Class.ofSummary`). -/
def classOf (s : Sig.Verify.Summary) : Badge := .ofClass (SigBadge.Class.ofSummary s)

/-- The worst class of a list (`none` for the empty list). -/
def worst (bs : List Badge) : Badge := bs.foldl Badge.worse .none

/-- **The document's badge** for the outcome of a verification: the shared rule's class
(`SigBadge.docClass`: the worst signature's, "not verified" without a verdict). -/
def docBadge (o : SigOutcome) : Badge := .ofOption (SigBadge.docClass o)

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
  cases s <;> simp [classOf, SigBadge.Class.ofSummary, Badge.ofClass]

/-- A signature's class is `valid` only for "covers the whole document". -/
theorem classOf_valid {s : Sig.Verify.Summary} (h : classOf s = .valid) : s = .validWhole := by
  cases s <;> simp_all [classOf, SigBadge.Class.ofSummary, Badge.ofClass]

/-- Different classes have different C numbers. -/
theorem Badge.code_inj {a b : Badge} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Badge.code] at h)

/-- **The badge says "valid" only when every signature covers the whole document** (each
verdict's summary is `validWhole`; with `WireVerdict.ofVerdict_valid` every check of each then
passed and its chain is trusted). -/
theorem docBadge_valid {vs : List WireVerdict} (h : docBadge (.verdicts vs) = .valid) :
    ∀ v ∈ vs, v.summary = .validWhole := by
  apply SigBadge.docClass_valid
  have hc := congrArg Badge.toClass? h
  unfold docBadge at hc
  rw [toClass?_ofOption] at hc
  exact hc

/-- **No badge exactly when the document has no signature field** (an outcome without a
verdict always shows one: "not verified"). -/
theorem docBadge_eq_none_iff (o : SigOutcome) : docBadge o = .none ↔ o = .verdicts [] := by
  rw [← SigBadge.docClass_eq_none_iff]
  constructor
  · intro h
    have hc := congrArg Badge.toClass? h
    unfold docBadge at hc
    rw [toClass?_ofOption] at hc
    exact hc
  · intro h
    simp [docBadge, h, Badge.ofOption]

/-- A file without a verdict (it does not open strictly) shows "not verified". -/
theorem docBadge_notVerified (w : String) : docBadge (.notVerified w) = .notVerified := rfl

/-- A failed request (the worker stopped, the deadline, anchors beyond the limits) shows
"not verified". -/
theorem docBadge_failed (w : String) : docBadge (.failed w) = .notVerified := rfl

/-- The badge of a verdict list is the class of one of its signatures (so it never claims more
than some signature's own summary), or `none` for no signature. -/
theorem docBadge_mem (vs : List WireVerdict) :
    docBadge (.verdicts vs) = .none ∨ ∃ v ∈ vs, docBadge (.verdicts vs) = classOf v.summary := by
  rcases hc : SigBadge.docClass (.verdicts vs) with _ | c
  · left
    simp [docBadge, hc, Badge.ofOption]
  · right
    obtain ⟨⟨w, hw, hwc⟩, _⟩ := SigBadge.docClass_verdicts hc
    refine ⟨w, hw, ?_⟩
    simp only [docBadge, hc, Badge.ofOption, classOf, ← hwc, SigBadge.classOf]

/-- **The badge is at least as bad as every signature's class** (by the C numbers, which order
the classes as `SigBadge.Class.rank` does). -/
theorem docBadge_upper (vs : List WireVerdict) :
    ∀ v ∈ vs, (classOf v.summary).code ≤ (docBadge (.verdicts vs)).code := by
  intro v hv
  rcases hc : SigBadge.docClass (.verdicts vs) with _ | c
  · rw [SigBadge.docClass_eq_none_iff, SigOutcome.verdicts.injEq] at hc
    subst hc
    cases hv
  · have hle := (SigBadge.docClass_verdicts hc).2 v hv
    have : (SigBadge.classOf v).rank ≤ c.rank := hle
    simp only [docBadge, hc, Badge.ofOption, classOf, code_ofClass]
    exact Nat.succ_le_succ this

/-- **The 14.10b badge, unchanged as a computation**: the document's badge is still the worst
class by C number over every signature (`worst`, a fold of `Badge.worse`); only the numbers moved
to the shared ranking (task 14.21: `unsupported` is its own class below `notTrusted`). -/
theorem docBadge_eq_worst (vs : List WireVerdict) :
    docBadge (.verdicts vs) = worst (vs.map fun v => classOf v.summary) := by
  have hup := (code_foldl_worse (vs.map fun v => classOf v.summary) .none).2
  rcases docBadge_mem vs with h | ⟨w, hw, he⟩
  · rw [h]
    rw [docBadge_eq_none_iff, SigOutcome.verdicts.injEq] at h
    subst h
    rfl
  · rw [he]
    apply Badge.code_inj
    apply Nat.le_antisymm
    · exact hup _ (List.mem_map.2 ⟨w, hw, rfl⟩)
    · rcases foldl_worse_mem (vs.map fun v => classOf v.summary) .none with hn | hm
      · unfold worst
        rw [hn]
        exact Nat.zero_le _
      · obtain ⟨u, hu, hue⟩ := List.mem_map.1 hm
        unfold worst
        rw [← hue, ← he]
        exact docBadge_upper vs u hu

/-- **Both shells show the same class on the same answer**: the macOS badge's class is the Tk
bar's kind (`App.Sigs.badge_kind`; both are `SigBadge.docClass`), for every answer of the worker
on a signed document. -/
theorem shells_agree (o : SigOutcome) :
    (docBadge o).toClass? = (App.Sigs.badge (App.Sigs.Known.ofOutcome true o)).map (·.kind) := by
  rw [App.Sigs.badge_kind]
  unfold docBadge
  exact toClass?_ofOption _

#guard docBadge (.verdicts []) == .none
#guard docBadge (.notVerified "x") == .notVerified
#guard docBadge (.verdicts [{ (default : WireVerdict) with summary := .unsupported "x" }]) ==
  .unsupported
#guard docBadge (.verdicts [{ (default : WireVerdict) with summary := .unsupported "x" },
  { (default : WireVerdict) with summary := .notTrusted none "y" }]) == .notTrusted
#guard docBadge (.verdicts [{ (default : WireVerdict) with summary := .invalid "x" },
  { (default : WireVerdict) with summary := .unsupported "y" }]) == .invalid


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
  | .unsupported => "signature unsupported"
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
  Flat.getU64 b 24 == 1 && Flat.getU64 b 32 == 5 && Flat.getU64 b 40 == 0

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

/-! ## Anchor folders and the anchor set of the macOS app (task 14.22b)

The app reads its trust anchors itself (AppKit's file I/O, recorded in its Files Touched log),
but what it keeps is decided here, by the 14.22a rules of `Views.Signatures` (the inspector's and
the Tk viewer's `loadAnchors`): a folder's entries are filtered and ordered by `anchorOrder`
(`anchorNames`: `*.der/*.cer/*.crt/*.pem` in any case, sorted by name), and the files' bytes
go into an `AnchorSet` (`anchorSetAdd`: `certsOfFile`, then `AnchorSet.add` under the session's
limits), which C holds as an opaque value. The certificates sent with a verification are
`anchorSetCerts` of that set, within `Limits.maxSigAnchors` / `maxSigAnchorBytes`
(`anchorSet_ok`), so the request is not refused for its anchors. -/

/-- The name of entry `i` of a folder listing (`""` past its end). -/
def nameAt (names : Array String) (i : Nat) : String := names[i]?.getD ""

/-- **The order an anchor folder is read in**: the indices of the entries of `names` that
`Views.Signatures.isAnchorName` keeps, sorted by name (`anchorOrder_names`: exactly
`Views.Signatures.anchorNames`). -/
def anchorOrder (names : Array String) : List Nat :=
  ((List.range names.size).filter fun i => Views.Signatures.isAnchorName (nameAt names i)).mergeSort
    fun i j => decide (nameAt names i ≤ nameAt names j)

/-- The listing read by index is the listing. -/
theorem map_nameAt_range (names : Array String) :
    (List.range names.size).map (nameAt names) = names.toList := by
  apply List.ext_getElem
  · simp
  · intro i _ h2
    have h : i < names.size := by simpa using h2
    simp [nameAt, h]

/-- **`anchorOrder` is the 14.22a rule**: the names at its indices are `anchorNames` of the
listing (the same filter, the same order). -/
theorem anchorOrder_names (names : Array String) :
    (anchorOrder names).map (nameAt names) = Views.Signatures.anchorNames names.toList := by
  unfold anchorOrder Views.Signatures.anchorNames
  rw [List.map_mergeSort (s := fun a b => decide (a ≤ b)) (fun _ _ _ _ => rfl)]
  rw [← map_nameAt_range names, List.filter_map]
  rfl

#guard (anchorOrder #["b.pem", "notes.txt", "a.der", "A.der", "c.CRT"]) == [3, 2, 0, 4]
#guard anchorOrder #[] == []

/-- The index list for C: the count, then each index (64-bit little-endian, `Flat.putU64`). -/
def anchorOrderBlob (names : Array String) : ByteArray :=
  let o := anchorOrder names
  o.foldl Flat.putU64 (Flat.putU64 .empty o.length)

/-- `anchorOrderBlob` for the C side (`safepdf_anchor_names`). -/
@[export safepdf_lean_anchor_names]
def anchorNamesC (names : Array String) : ByteArray := anchorOrderBlob names

/-- The limits the app's anchor set is bounded by: the session's (`Limits.default`, as the C
API's documents use). -/
def anchorLimits : Limits := Limits.default

/-- The empty anchor set (`safepdf_anchor_set_new`). -/
@[export safepdf_lean_anchor_set_empty]
def anchorSetEmpty (_ : Unit) : Views.Signatures.AnchorSet := {}

/-- Adds an anchor file's bytes, read from `src` (a path, for the notes): its certificates
(`certsOfFile`: every `CERTIFICATE` block of a PEM file, or the bytes as DER) as far as they fit
(`AnchorSet.add`: past the limit the set is full, with a note). -/
@[export safepdf_lean_anchor_set_add]
def anchorSetAdd (a : Views.Signatures.AnchorSet) (src : String) (bytes : ByteArray) :
    Views.Signatures.AnchorSet :=
  a.add anchorLimits src (Views.Signatures.certsOfFile bytes)

/-- A source that could not be read (`src: why`, a note; nothing added). -/
@[export safepdf_lean_anchor_set_skip]
def anchorSetSkip (a : Views.Signatures.AnchorSet) (src why : String) :
    Views.Signatures.AnchorSet :=
  a.skip src why

/-- Whether the set is full (no further file should be read). -/
@[export safepdf_lean_anchor_set_full]
def anchorSetFull (a : Views.Signatures.AnchorSet) : UInt8 := if a.full then 1 else 0

/-- The set's certificates for C: their number, then each one's length and bytes
(`decodeAnchors`' format). -/
@[export safepdf_lean_anchor_set_certs]
def anchorSetCerts (a : Views.Signatures.AnchorSet) : ByteArray :=
  a.certs.foldl (fun b c => Flat.putU64 b c.size ++ c) (Flat.putU64 .empty a.certs.length)

/-- The set's notes for C, one per line (NUL characters replaced, `Flat.cText`). -/
@[export safepdf_lean_anchor_set_notes]
def anchorSetNotes (a : Views.Signatures.AnchorSet) : String :=
  Flat.cText ("\n".intercalate a.notes)

/-- Skipping a source keeps the set within the limits. -/
theorem AnchorSet_skip_bounded (a : Views.Signatures.AnchorSet) (src why : String)
    (h : a.Bounded anchorLimits) : (anchorSetSkip a src why).Bounded anchorLimits := h

/-- **Every anchor set the app builds is within the limits** (from `anchorSetEmpty` by
`anchorSetAdd` and `anchorSetSkip`: `AnchorSet.add_bounded`). -/
inductive Built : Views.Signatures.AnchorSet → Prop where
  /-- The empty set. -/
  | empty : Built (anchorSetEmpty ())
  /-- A file added. -/
  | add {a : Views.Signatures.AnchorSet} (src : String) (b : ByteArray) :
      Built a → Built (anchorSetAdd a src b)
  /-- A source skipped. -/
  | skip {a : Views.Signatures.AnchorSet} (src why : String) :
      Built a → Built (anchorSetSkip a src why)

/-- A built set is bounded. -/
theorem Built.bounded {a : Views.Signatures.AnchorSet} (h : Built a) :
    a.Bounded anchorLimits := by
  induction h with
  | empty => exact Views.Signatures.AnchorSet.empty_bounded _
  | add src b _ ih => exact Views.Signatures.AnchorSet.add_bounded _ _ _ _ ih
  | skip src why _ ih => exact ih

/-- **The certificates of a built set pass the worker's anchor check** (`Protocol.anchorsOk`
under the session's limits): a verification is not refused for anchors the app collected. -/
theorem anchorSet_ok {a : Views.Signatures.AnchorSet} (h : Built a) :
    Worker.Protocol.anchorsOk anchorLimits a.certs = true := by
  obtain ⟨h1, h2, h3⟩ := h.bounded
  have h4 : (a.certs.map ByteArray.size).sum ≤ anchorLimits.maxSigAnchorBytes := by
    rw [← h3]; exact h2
  simp only [Worker.Protocol.anchorsOk, Worker.Protocol.anchorBytes, Bool.and_eq_true]
  exact ⟨decide_eq_true h1, decide_eq_true h4⟩

#guard (anchorSetFull ((List.range 1025).foldl
  (fun a i => anchorSetAdd a s!"f{i}" (ByteArray.mk #[1])) (anchorSetEmpty ()))) == 1
#guard ((List.range 1024).foldl
  (fun a i => anchorSetAdd a s!"f{i}" (ByteArray.mk #[1])) (anchorSetEmpty ())).certs.length == 1024
#guard (anchorSetNotes (anchorSetSkip (anchorSetEmpty ()) "/a/x.der" "unreadable")) ==
  "/a/x.der: unreadable"
#guard ((decodeAnchors (anchorSetCerts (anchorSetAdd (anchorSetEmpty ()) "x"
  (ByteArray.mk #[7, 8])))).map (·.map (·.toList))) == some [[7, 8]]

end SafePdf.Shell.Ffi.Sigs
