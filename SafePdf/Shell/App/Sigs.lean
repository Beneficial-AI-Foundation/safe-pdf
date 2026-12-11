import SafePdf.Shell.Worker.Client
import SafePdf.Shell.Views.Signatures

/-!
# Signature status of the open document: the Tk-free model (task 14.10a)

Plan.md §6 Phase 14 ("Signature verification": the viewers show a badge and a details panel),
`docs/signatures.md` (the honest-status vocabulary), ledger Decisions 14.11 (trust anchors are
data the shells supply) and 14.19/14.20 ("not verified" files).

The Tk viewer never verifies a signature itself: after an open it asks the document worker
(`verifySigs anchors now`, task 14.9) and keeps what came back as a `Known` value. This module
turns that value into

* the **badge** of the signature bar under the toolbar (`badge`): the projected verdict's own
  texts (`WireVerdict.headline`, which is the core's `SigVerdict.headline`:
  `WireVerdict.ofVerdict_headline`), for several signatures the weakest one's with a count,
  and `not verified (why)` when there is no verdict; **no badge** for a document without
  signature fields and while the worker has not answered yet;
* the **details panel** (`detailLines`): per signature the field and page, the headline, the
  signer, the claimed signing times marked unverified, the coverage statement (revisions,
  objects changed, trailer changes, bytes after the signed revision that are not displayed),
  each check with its reason, the chain path, "revocation: not checked" and the verdict's notes
  (`WireVerdict.notes`); the status words are the inspector's (`Views.Signatures`).

**Never optimistic** (`badge_not_optimistic`): the badge's kind is at least as bad as every
verdict's, so a "valid" badge means every signature covers the whole document
(`badge_valid`); a worker that failed or stalled gives `not verified (…)`
(`ofOutcome_failed`), never a stale or valid badge. A file that does not open strictly has no
verdict (`SigOutcome.notVerified`): it shows `not verified (…)` when the worker's facts of the
leniently opened document say it is signed (`Protocol.SigFacts`), and no badge otherwise —
every repaired unsigned file would else carry the bar. (A failure is shown either way: whether
the strict reader would find signature fields is then unknown.)
-/

namespace SafePdf.Shell.App.Sigs

open SafePdf.Shell.Worker (SigOutcome)
open SafePdf.Shell.Worker.Protocol (WireVerdict WireRange WireCoverage WireChain)
open SafePdf.Core.Sig.Verify (Summary)
open SafePdf.Shell.Views.Signatures (cmsText digestText signatureText essText keyText
  chainStatusText changesText)

/-! ## What the viewer knows -/

/-- **The signature status of the open document**, as far as the viewer knows it. -/
inductive Known where
  /-- Nothing to show: no document, a document whose answer was for another one, or an unsigned
  document that does not open strictly. -/
  | idle
  /-- Asked; the worker has not answered yet (no badge: neither stale nor optimistic). -/
  | pending
  /-- The worker's verdicts, one per signature field in harvest order (empty: no field). -/
  | verdicts (vs : List WireVerdict)
  /-- **No verdict**: the file does not open strictly, the worker failed or stalled, or the
  request was refused; `why` says which. -/
  | notVerified (why : String)
  deriving DecidableEq, Inhabited

/-- **What an answer of the worker means** (`Worker.SigOutcome`): verdicts as they are; a file
that does not open strictly is "not verified" when the leniently opened document is signed
(`signed`: the worker's `SigFacts`, not `unsigned`), else nothing; a failure (deadline, a
stopped worker, anchors beyond the limits) is always "not verified". -/
def Known.ofOutcome (signed : Bool) : SigOutcome → Known
  | .verdicts vs => .verdicts vs
  | .notVerified why => if signed then .notVerified why else .idle
  | .failed why => .notVerified why

/-- The verdicts of a status (none unless `verdicts`). -/
def Known.verdicts? : Known → List WireVerdict
  | .verdicts vs => vs
  | _ => []

/-! ## The badge -/

/-- The kind of a badge, from good to bad; it picks the bar's colours. -/
inductive Kind where
  /-- Valid and covering the whole document. -/
  | valid
  /-- Valid, but the document changed after signing (objects, trailer entries, bytes that are
  not displayed) or later revisions are not covered. -/
  | changed
  /-- The cryptography holds, the signer is not trusted (no anchor reached, expired, …). -/
  | notTrusted
  /-- A format or algorithm this verifier does not check. -/
  | unsupported
  /-- A check failed. -/
  | invalid
  /-- No verdict. -/
  | notVerified
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a summary. -/
def Kind.ofSummary : Summary → Kind
  | .validWhole => .valid
  | .validChanged _ | .validTrailer .. | .validUnshown _ => .changed
  | .notTrusted .. => .notTrusted
  | .unsupported _ => .unsupported
  | .invalid _ => .invalid

/-- How bad a kind is (0: valid). -/
def Kind.rank : Kind → Nat
  | .valid => 0 | .changed => 1 | .notTrusted => 2 | .unsupported => 3 | .invalid => 4
  | .notVerified => 5

/-- The bar's background and text colours. -/
def Kind.colors : Kind → String × String
  | .valid => ("#d8f5d0", "#0c4a00")
  | .changed => ("#fff1c2", "#5c4400")
  | .notTrusted => ("#ffe1c2", "#6b3000")
  | .unsupported => ("#ffe1c2", "#6b3000")
  | .invalid => ("#ffd6d6", "#7a0000")
  | .notVerified => ("#e4e4e8", "#2b2a33")

/-- The kind of a verdict. -/
def kindOf (v : WireVerdict) : Kind := Kind.ofSummary v.summary

/-- **The weakest verdict**: the first of the highest `Kind.rank` (`none`: no verdict). -/
def worst : List WireVerdict → Option WireVerdict
  | [] => none
  | v :: vs =>
    match worst vs with
    | none => some v
    | some w => if (kindOf w).rank ≤ (kindOf v).rank then some v else some w

/-- **The badge**: its kind and its text. -/
structure Badge where
  /-- The kind (the colours). -/
  kind : Kind
  /-- The text: the verdict's headline, or `not verified (why)`. -/
  text : String
  deriving DecidableEq, Repr

/-- **The badge of a status** (`none`: no badge). One signature: its headline (the summary and
"revocation not checked"); several: `N signatures: ` (all of the weakest one's kind) or
`K of N signatures: ` before the weakest one's headline; no verdict: `not verified (why)`. -/
def badge : Known → Option Badge
  | .idle | .pending => none
  | .notVerified why => some ⟨.notVerified, s!"not verified ({why})"⟩
  | .verdicts vs =>
    match worst vs with
    | none => none
    | some w =>
      let n := vs.length
      let k := (vs.filter fun v => kindOf v == kindOf w).length
      let pre := if n == 1 then "" else if k == n then s!"{n} signatures: "
        else s!"{k} of {n} signatures: "
      some ⟨kindOf w, pre ++ w.headline⟩

/-! ## The badge is never optimistic -/

/-- The weakest verdict is one of them. -/
theorem worst_mem (vs : List WireVerdict) (w : WireVerdict) (h : worst vs = some w) : w ∈ vs := by
  induction vs generalizing w with
  | nil => simp [worst] at h
  | cons v vs ih =>
    simp only [worst] at h
    split at h
    · cases h; simp
    · rename_i w' hw
      split at h
      · cases h; simp
      · cases h; exact List.mem_cons_of_mem _ (ih _ hw)

/-- A verdict list has a weakest verdict exactly when it is not empty. -/
theorem worst_isSome (vs : List WireVerdict) : (worst vs).isSome = !vs.isEmpty := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    simp only [worst, List.isEmpty_cons, Bool.not_false]
    split
    · rfl
    · split <;> rfl

/-- Every verdict is at most as bad as the weakest one. -/
theorem worst_max (vs : List WireVerdict) (w : WireVerdict) (h : worst vs = some w) :
    ∀ v ∈ vs, (kindOf v).rank ≤ (kindOf w).rank := by
  induction vs generalizing w with
  | nil => simp [worst] at h
  | cons v vs ih =>
    simp only [worst] at h
    split at h
    · rename_i hn
      cases h
      intro u hu
      cases hu with
      | head => exact Nat.le_refl _
      | tail _ hu =>
        have hs := worst_isSome vs
        rw [hn] at hs
        cases vs with
        | nil => cases hu
        | cons x xs => simp at hs
    · rename_i w' hw
      have ihw := ih w' hw
      split at h
      · rename_i hle
        cases h
        intro u hu
        cases hu with
        | head => exact Nat.le_refl _
        | tail _ hu => exact Nat.le_trans (ihw u hu) hle
      · rename_i hle
        cases h
        intro u hu
        cases hu with
        | head => exact Nat.le_of_lt (Nat.lt_of_not_le hle)
        | tail _ hu => exact ihw u hu

/-- **The badge is never more optimistic than any verdict**: its kind ranks at least as bad as
the kind of every verdict of the status. -/
theorem badge_not_optimistic (k : Known) (b : Badge) (h : badge k = some b) :
    ∀ v ∈ k.verdicts?, (kindOf v).rank ≤ b.kind.rank := by
  cases k with
  | idle => simp [badge] at h
  | pending => simp [badge] at h
  | notVerified why => intro v hv; simp [Known.verdicts?] at hv
  | verdicts vs =>
    simp only [badge] at h
    split at h
    · cases h
    · rename_i w hw
      cases h
      exact worst_max vs w hw

/-- **A valid badge means every signature is valid and covers the whole document.** -/
theorem badge_valid (k : Known) (b : Badge) (h : badge k = some b) (hv : b.kind = .valid) :
    ∀ v ∈ k.verdicts?, v.summary = .validWhole := by
  intro v hm
  have hr := badge_not_optimistic k b h v hm
  rw [hv] at hr
  unfold kindOf at hr
  cases hs : v.summary <;> simp_all [Kind.ofSummary, Kind.rank]

/-- **A document without signature fields has no badge**, nor one whose verification is still
running. -/
theorem badge_none_iff (k : Known) :
    badge k = none ↔ k = .idle ∨ k = .pending ∨ k = .verdicts [] := by
  cases k with
  | idle => simp [badge]
  | pending => simp [badge]
  | notVerified why => simp [badge]
  | verdicts vs =>
    cases vs with
    | nil => simp [badge, worst]
    | cons v vs =>
      have hs := worst_isSome (v :: vs)
      simp only [badge]
      split
      · rename_i hw; rw [hw] at hs; simp at hs
      · simp

/-- **A failed or stalled worker shows "not verified"**, whatever the document. -/
theorem ofOutcome_failed (signed : Bool) (why : String) :
    badge (Known.ofOutcome signed (.failed why)) = some ⟨.notVerified, s!"not verified ({why})"⟩ :=
  rfl

/-- **A signed file without a verdict shows "not verified"** with the reason. -/
theorem ofOutcome_notVerified (why : String) :
    badge (Known.ofOutcome true (.notVerified why)) =
      some ⟨.notVerified, s!"not verified ({why})"⟩ := rfl

/-! ## The details panel -/

/-- `ok [0 a b c]` or `bad (tag: detail)`. -/
def rangeText : WireRange → String
  | .ok a b c => s!"ok [0 {a} {b} {c}]"
  | .bad t d => if d.isEmpty then s!"bad ({t})" else s!"bad ({t}: {d})"

/-- The coverage statement: the revisions covered, the objects changed after signing, the
trailer changes and the bytes after the signed revision that are not displayed (tasks 14.19,
14.20; the bytes only when every revision is covered, as the inspector says them). -/
def coverageText (v : WireVerdict) : String :=
  match v.coverage with
  | .ok k n ch =>
    s!"revisions {k} of {n}; changed after signing: {changesText ch}" ++
      String.join (v.trailerChanges.map fun c => s!"; {c.text}") ++
      (if k == n && v.trailing != 0 then
        s!"; {v.trailing} bytes after the covered end not displayed" else "")
  | .bad t d => if d.isEmpty then s!"bad ({t})" else s!"bad ({t}: {d})"
  | .notChecked => "not checked"

/-- An optional text, `-` when absent. -/
def optText : Option String → String
  | some s => s
  | none => "-"

/-- The block of signature `i` (1-based) of `n`. -/
def verdictBlock (i n : Nat) (v : WireVerdict) : List String :=
  let page := match v.page with
    | some p => s!", page {p + 1}"
    | none => ""
  let chain := match v.chain with
    | some c => s!"{chainStatusText c.status} ({c.reason})"
    | none => "none (no signer certificate)"
  let path := match v.chain with
    | some c => c.path.map fun s => s!"      {s}"
    | none => []
  let signer := match v.signerName, v.signer with
    | some cn, some s => s!"{cn} ({s})"
    | some cn, none => cn
    | none, s => optText s
  [ s!"Signature {i} of {n}: field {optText v.fieldText}{page}"
  , s!"  {v.headline}"
  , s!"  signer:        {signer}"
  , s!"  signing time:  {optText (v.signingTime.map (·.text))} (claimed by the signer, not verified)"
  , s!"  /M:            {optText v.dictTimeText} (claimed by the signer, not verified)"
  , s!"  coverage:      {coverageText v}"
  , s!"  byte range:    {rangeText v.byteRange}"
  , s!"  container:     {cmsText v.cms}"
  , s!"  digest:        {digestText v.digest}"
  , s!"  signature:     {signatureText v.signature}"
  , s!"  ESS:           {essText v.ess}"
  , s!"  key:           {keyText v.keyMatch}"
  , s!"  chain:         {chain}" ] ++
  (if path.isEmpty then [] else "    path (signer first):" :: path) ++
  [ s!"  revocation:    not checked"
  , s!"  subfilter:     {optText v.subFilter}" ] ++
  v.notes.map (s!"  note: " ++ ·)

/-- **The details panel's text**: what was used (the time, the anchors), then per signature its
block (`verdictBlock`); or why there is no verdict. `now`: the time asked about (seconds since
the Unix epoch), `anchors`: the number of certificates passed, `skipped`: anchor files that could
not be read. -/
def detailLines (k : Known) (now : Option Int) (anchors : Nat) (skipped : List String) :
    List String :=
  let head :=
    [ "Signatures are checked by the document worker; revocation (CRL, OCSP) is never checked."
    , s!"Time for certificate validity: {(now.map fun t => (Core.Sig.X509.Time.ofUnix t).render).getD "-"}"
    , s!"Trust anchors: {anchors} certificate{if anchors == 1 then "" else "s"} (--anchor files)" ] ++
    skipped.map (s!"  skipped: " ++ ·)
  match k with
  | .idle => head ++ ["", "No signature status."]
  | .pending => head ++ ["", "Verifying…"]
  | .notVerified why =>
    head ++ ["", s!"Not verified: {why}",
      "Nothing about this document's signatures has been checked."]
  | .verdicts [] => head ++ ["", "The document has no signature fields."]
  | .verdicts vs =>
    let idx := (List.range vs.length).map (· + 1)
    head ++ (idx.zip vs).flatMap fun (i, v) => "" :: verdictBlock i vs.length v

/-! ## The Tk side's constant script -/

/-- The Tcl variable holding the badge's text (`.sigbar.t -textvariable`). -/
def badgeVar : String := "::safepdf::sigBadge"

/-- The Tcl variable holding the details panel's text (`::safepdf::sigFill`). -/
def textVar : String := "::safepdf::sigText"

/-- **The signature bar and the details panel** (constant Tcl, run once after the window is
built): the bar `.sigbar` (badge label `.sigbar.t` showing `badgeVar`, the button "Signature
details…" emitting `sigDetails`) and its rule `.sigline`, both unpacked until a badge is shown;
`::safepdf::sigPanel` opens the read-only window `.sigs` and `::safepdf::sigFill` puts
`textVar` into it (when it exists). Data only through the two variables. -/
def barScript : String := "
set ::safepdf::sigBadge {}
set ::safepdf::sigText {}
frame .sigbar -borderwidth 0 -background #e4e4e8
label .sigbar.t -textvariable ::safepdf::sigBadge -anchor w -justify left -font ::safepdf::fBar \
  -padx 8 -pady 5 -borderwidth 0 -background #e4e4e8
ttk::button .sigbar.d -text {Signature details…} -takefocus 0 -command {::safepdf::emit sigDetails}
pack .sigbar.d -side right -padx 6 -pady 2
pack .sigbar.t -side left -fill x -expand 1
frame .sigline -height 1 -background $::safepdf::col(line)
proc ::safepdf::sigFill {} {
  if {![winfo exists .sigs]} return
  .sigs.t configure -state normal
  .sigs.t delete 1.0 end
  .sigs.t insert end $::safepdf::sigText
  .sigs.t configure -state disabled
}
proc ::safepdf::sigPanel {} {
  set w .sigs
  if {![winfo exists $w]} {
    toplevel $w
    wm title $w {Signatures}
    text $w.t -width 104 -height 32 -wrap word -font TkFixedFont -borderwidth 0 -padx 8 -pady 6 \
      -yscrollcommand [list $w.ys set]
    ttk::scrollbar $w.ys -orient vertical -command [list $w.t yview]
    ttk::frame $w.b
    ttk::button $w.b.close -text Close -command [list wm withdraw $w]
    pack $w.b.close -side right -padx 8 -pady 6
    grid $w.t $w.ys -sticky nsew
    grid $w.b - -sticky ew
    grid columnconfigure $w 0 -weight 1
    grid rowconfigure $w 0 -weight 1
    wm protocol $w WM_DELETE_WINDOW [list wm withdraw $w]
    bind $w <Escape> [list wm withdraw $w]
    ::safepdf::cancelBind $w [list wm withdraw $w]
  }
  ::safepdf::sigFill
  wm deiconify $w
  raise $w
}
"

#guard badge .idle == none && badge .pending == none && badge (.verdicts []) == none
#guard badge (.notVerified "x") == some ⟨.notVerified, "not verified (x)"⟩
#guard (badge (.verdicts [{ (default : WireVerdict) with summary := .validWhole }])).map (·.text) ==
  some "valid, covers the whole document; revocation not checked"
#guard (badge (.verdicts [{ (default : WireVerdict) with summary := .validWhole },
    { (default : WireVerdict) with summary := .invalid "digest mismatch" }])) ==
  some ⟨.invalid, "1 of 2 signatures: invalid: digest mismatch; revocation not checked"⟩
#guard (badge (.verdicts [{ (default : WireVerdict) with summary := .validChanged 2 },
    { (default : WireVerdict) with summary := .validChanged 3 }])).map (·.text) ==
  some "2 signatures: valid, 2 objects changed after signing; revocation not checked"
#guard Known.ofOutcome false (.notVerified "x") == .idle &&
  Known.ofOutcome true (.notVerified "x") == .notVerified "x" &&
  Known.ofOutcome false (.failed "y") == .notVerified "y"

end SafePdf.Shell.App.Sigs
