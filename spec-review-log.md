# Spec review: decisions and fixes

Working log for the walk through [spec-review-top-level-theorems.md](spec-review-top-level-theorems.md)
(review of commit d08d672). Branch: `spec-review-fixes`. One section per group, in the order
discussed. Each records what the review claimed, whether the claim was accepted, what the human
decided, and what was changed.

## Group 1: `no_network`, `no_camera`, `no_microphone` (2026-12-11)

**Review verdict:** REJECT, all three. The theorems say only that the hand-written label table
`Op.cap` gives no operation the label `network`, `camera` or `microphone`. Nothing checks a
label against what the operation does, and neither the monitor nor the interpreter reads it.

**Assessment:** facts accepted (checked: `SafePdf/Shell/Effect.lean:461-488`; no `.cap` in
`SafePdf/Shell/Run.lean`). Verdict accepted only in part: `specs.csv` already called the
theorems markers, but `docs/safety.md`, `docs/comparison.md` and `README.md` presented the
claim as proven behaviour. No cheap way to make the theorems meaningful, because the
interpreter is `IO` code over external functions.

**Decision (human):** keep the three rows in `specs.csv` as disclosed markers; fix the
documents.

**Fixes:**

* `specs.csv`, `no_network` row: says "labelled a network operation", states that the theorem
  checks labels and not behaviour, and adds that the two Tcl operations are kept from
  networking by the Tcl word check and the removal of Tcl's `socket`, not by this theorem.
* `specs.csv`, `no_camera` and `no_microphone` rows: "labelled", and "checks the labels, not
  what the operations do" in place of "holds because none exists".
* `docs/safety.md` §2.6 table: level changed from **Proven** to **Proven** (labels only);
  behaviour: reviewed + CI-enforced, with the reason.
* `docs/comparison.md` capability row: camera, microphone and network moved out of the
  "Proven" clause into "by design, not by proof".
* `README.md` capabilities bullet: same change. Not named in the review; found by searching
  for the claim.

**Not changed:** the Lean theorems, `scripts/axioms.lean`, `Plan.md`, `progress.md`.
`specs.csv` still parses with four columns in every row. Gate passed; commit `5a9650a`.

## Group 2: chain and page-tree theorems (2026-12-11)

`loadChain_cycle_rejected`, `openDoc_cycle_error`, `walk_shared_error`,
`resolveEntry_eq_some_iff`, `loadChain_terminates`, and the gap "budgeted readers are unproved
at the default limits".

**Review verdict:** CHANGE LEAN SPEC, all five. The theorems are about the readers without the
decode budget (`loadChain`, `walk`, `openDoc`); the viewer runs the budgeted twins
(`loadChainB`, `walkB`, `ofSession`), and the bridges between them need more budget than the
defaults give. `loadChain_terminates` is `∃ r, f x = r`, true of any function.
`resolveEntry` is a spec-side definition. The `walk_shared_error` docstring claims a case its
hypothesis excludes.

**Assessment:** main finding accepted. Checked: `Api` opens through `ofSession` and
`loadChainB`; `loadChainB_eq` needs `maxRevisions · decodeAllowance`, at least
4096 · 9 · 256 MiB (about 9 TiB); `ofSession_eq` needs one `decodeAllowance`, at least
2.25 GiB, left at the end; the default total is 1 GiB. The review's "about 2.25 GiB" is the
page-tree figure; the chain bridge needs 4096 times more. Practical risk judged low: `stepB`
has the same visited-offset check as `step`, and the cycle fixtures are rejected in tests.
For `loadChain_terminates` the csv already called the theorem a marker; a real bound exists
(`loadChainCounted_calls_le`). One correction to the review: the unbudgeted `loadChain` is
not unused by shipped code; the save path's re-open check (`Write/Incremental.lean`) and the
inspector's xref view call it.

**Decision (human):** wording only. No proof task for the one-way bridge.

**Fixes:**

* `specs.csv`, the five rows: each now says the statement is about the reader without the
  decoded-bytes budget, that the viewer runs a budgeted twin with the same checks, and that
  the proved link does not apply at the default limits. The `loadChain_terminates` row also
  mentions the separate proved work bound.
* `docs/safety.md`: rows S2 and S6 carry the caveat; new item 5 under "Close the stated proof
  gaps" states the gap, the numbers and what closing it would need.
* `docs/comparison.md` (rows S2, S6) and `docs/safedocs-comparison.md` (termination row):
  same caveat, pointing to safety.md.
* Docstrings: `walk_shared_error` (`Spec/Doc.lean`) no longer claims the
  one-parent-lists-it-twice case; `loadChainB_eq` (`Core/Xref/Chain.lean`) and `ofSession_eq`
  (`Core/Doc.lean`) say their hypotheses hold for no input at `Limits.default`.

**Left open (by decision):** no theorem on the viewer's path for cycle rejection or
newest-revision-wins. The review's `sorry` statements (`loadChainB_cycle_rejected`,
`ofSession_cycle_error`, `walkB_shared_error`) and its proved `openBytes_lookup_newest` were
not added. Closing the gap needs, for each byte filter, that lowering the output cap never
changes a successful result; no such lemma exists.

**Not changed:** theorem statements, `scripts/axioms.lean`, `Plan.md`, `progress.md`.

## Group 3: the save theorems (2026-12-11)

`c7`, `writeAnnots_value`, `c7Update`, and the gap "the rewritten page dictionary is
unconstrained".

**Review verdict:** `c7` CHANGE LEAN SPEC (nothing says the planned object is the page at the
index); `writeAnnots_value` ACCEPT WITH MINOR CHANGES (the `EncKept` hypothesis is unused);
`c7Update` ACCEPT WITH MINOR CHANGES (the Lean proves more than the row says). Gap, rated most
damaging: a writer that dropped `/Contents` from each rewritten page would satisfy all three.

**Assessment:** all four accepted. The code is right (`PagePlan.newDict` is `setKey` on the
old dictionary); only the headline statements were missing. Two points beyond the review:
`c7Update` had the same page-index hole as `c7`; and the viewer's Save always calls the
general writer (`writeUpdate`, through `Annots.writeEdits`), never `writeAnnots`, so `c7` and
`writeAnnots_value` describe an entry point the viewer does not use.

**Decision (human):** add the proofs.

**Fixes:**

* New theorem `Spec.Write.writeUpdate_page_kept` (`SafePdf/Spec/Write.lean`): each planned
  page is the page of the document at its index, and its dictionary on the strictly re-opened
  result agrees with the original on every key except `/Annots`. Proved from
  `writeUpdate_annots`, `planUpdate_page` and `newDict_lookup_ne`. Listed in
  `scripts/axioms.lean`; the three standard axioms only.
* `c7` and `c7Update`: the per-page clause gains
  `∃ pg, doc.pages[pp.index]? = some pg ∧ pg.num = pp.num ∧ pg.gen = pp.gen` (from
  `plan_page`, `planUpdate_page`). Docstrings updated. Nothing else used either theorem.
* `specs.csv`: the `c7` and `c7Update` rows say the rewritten object is the page at that
  position; the `c7Update` row lists what the Lean also proves and says it is the writer the
  viewer calls; the `c7` row says it describes the add-only case. New row
  `writeUpdate_page_kept`. The `writeAnnots_value` row is replaced by `c7Value'` (the viewer's
  writer, no `EncKept`), which states its remaining condition and that the condition is proved
  only for the unbudgeted open (group 2). The file now has 41 theorem rows.
* `docs/safety.md`, C7 row: names `writeUpdate_page_kept` and says `c7Update` is the viewer's
  writer.

**Checks:** `lake build` (565 jobs) and `scripts/check-hygiene.sh` pass (axioms OK, 1250
checked). Test suites not run, by agreement: no running code changed.

**Left open:** the hypothesis `Open.openFile limits doc.file.bytes = .ok doc.file` of the
value-level theorems is proved for `Doc.openDoc` (`openFile_self`), not for the budgeted open
the viewer uses. Same gap as group 2.

## Group 4: size and work limits (2026-12-11)

`decodeStream_size_le`, `Pool.used_le_ceiling`, `flateDecodeW_steps_le`.

**Review verdict:** `decodeStream_size_le` CHANGE LEAN SPEC (the listed theorem is about the
unbudgeted decoder; page content, fonts and images use `decodeStreamB`);
`Pool.used_le_ceiling` CHANGE LEAN SPEC (the theorem is the structure's own field and nothing
says the ceiling stays fixed); `flateDecodeW_steps_le` ACCEPT WITH MINOR CHANGES (the row does
not say the predictor pass is outside the count, or that table building is a modelled cost).

**Assessment:** all three accepted; none serious.

* Decode size: a listing fix, not a proof gap. The budgeted decoder already has its own
  theorem, `Filter.decodeStreamB_size_le`, already in `scripts/axioms.lean`. The plain decoder
  is still called in two places (`Core/Raster/Image.lean:1787`, `Shell/Views/Svg.lean:701`).
* Pool: every operation keeps the ceiling in the code (`reserve` and `release` copy
  `p.ceiling`), and the viewer sets its two pools only from `Pool.empty` in its initial state
  and from the results of `release` and `admit`. Stated lemmas exist for `release` and
  `makeRoom` only. Shell code could still build a new pool, whatever is proved.
* Flate: confirmed from the cost-model notes in `Spec/FlateWork.lean`.

**Decision (human):** wording only. No new pool theorem.

**Fixes:**

* `specs.csv`: the decode-size row now names `decodeStreamB_size_le` and says the plain
  decoder has the same bound by `decodeStream_size_le`. The Flate row says the count covers
  the unpacking pass only, that table building is charged by a formula, and names the bridge
  theorems (`flateDecodeW_fst`, `flateDecode_cap`). The pool row says the theorem does not
  state that the ceiling stays the same, and which operations have that stated.
* `docs/safety.md` (S3 row), `docs/comparison.md`, `docs/safedocs-comparison.md`: name
  `decodeStreamB_size_le` next to `decodeStream_size_le`; the safety row adds that the Flate
  work bound does not count the predictor pass.
* `docs/viewer.md` (budget table): the pool row says ceiling-fixedness is not part of
  `Pool.used_le_ceiling`.

**Not changed:** any Lean file, `scripts/axioms.lean`, `Plan.md`, `progress.md`.

**Checks:** `specs.csv` re-parsed (4 columns per row; the other rows are byte-identical). No
build or gate run: documentation and the csv only.

**Left open:** no theorem says that `reserve`, `admit` and `admitPhoto` keep the ceiling
(the review's `Pool.used_le_fixed_ceiling`). No work bound covers the predictor pass.

## Group 5: the lexer and the object reader (2026-12-11)

`lexAll_eq`, `parseObj_ok_iff`, `parseObject_print`.

**Review verdict:** `lexAll_eq` CHANGE LEAN SPEC (the viewer never calls `lexAll`; it calls
`Lex.next` at file offsets, and the existing `next_eq` covers every position);
`parseObj_ok_iff` ACCEPT WITH MINOR CHANGES ("to the end" means the end of the whole buffer,
so an object followed by binary stream data is outside the theorem); `parseObject_print`
ACCEPT WITH MINOR CHANGES (the docstring claims only white space follows the returned
position, which `∃ r` does not give).

**Assessment:** all three accepted.

* `lexAll_eq`: `Core.Lex.lexAll` is called only by two test helpers (`Core/Lex.lean:452`,
  `:458`). A listing fix: `Spec.LexEquiv.next_eq` is proved and in `scripts/axioms.lean`.
* `parseObj_ok_iff`: rated more serious here than in the review. The hypothesis `LexFrom`
  needs lexing to reach the end of input, the lexer returns errors on stray bytes, and the
  viewer reads objects at offsets in the whole file (`parseIndirectBodyWith`). So the theorem
  applies to few objects of a real file. It does apply inside a decoded object stream
  (`Core/Xref/ObjStmDecode.lean:244`). No existing theorem closes this.
* `parseObject_print`: the csv row was already right; only the docstring overstated.

**Decision (human):** listing and wording fixes; no new proof.

**Fixes:**

* `specs.csv`: the lexer row names `SafePdf.Spec.LexEquiv.next_eq` (fully qualified: there
  is also `Spec.PrefixStable.next_eq`) and says "at every position"; `lexAll_eq` is mentioned
  as a consequence. The object-reader row says an object with binary stream data after it is
  outside the theorem and that this is the usual case in real files.
* `docs/safety.md`: the C5 row says the object parser's equivalence is conditional; new item 6
  under "Close the stated proof gaps" (object-parser equivalence at file offsets).
* `docs/comparison.md`, `docs/safedocs-comparison.md`: the C5 rows carry the same condition.
* `SafePdf/Spec/RoundTripCore.lean` (docstring only): `parseObject_print` no longer claims
  anything about the returned position.

**Not changed:** theorem statements, `scripts/axioms.lean`, `Plan.md`, `progress.md`.

**Checks:** `specs.csv` re-parsed (4 columns per row; the other rows are byte-identical).
`lake env lean SafePdf/Spec/RoundTripCore.lean` passes. No build or gate run, by the standing
agreement: one docstring is the only Lean change.

**Left open:** a theorem relating the fast object reader to the grammar that asks only for
the tokens up to just past the object to tokenize (safety.md proof gap 6).
`Spec.PrefixStable.parseObj_ext` is a possible starting point.

## Group 6: the page runner and render geometry (2026-12-11)

`step_iff_exec`, `toScreen_eq`, and the gaps "the page runner is unspecified" and "render size
and orientation are unpinned".

**Review verdict:** `step_iff_exec` CHANGE LEAN SPEC (it is about the kernel `Interp.exec`;
the page runner `Run.stepR` overrides ten operators and expands forms, and nothing ties the
runner to the kernel); `toScreen_eq` CHANGE LEAN SPEC (proved by `rfl`, never mentions
`renderPage`). Gaps: `stepR` is unspecified; a 0×0 image satisfies `renderPage_size`, and a
view matrix with 90° and 270° swapped satisfies both round trips and `toScreen_eq`.

**Assessment:** all four findings accepted.

* Runner: `stepR` (`Core/Content/Run.lean:1341`) handles `Do` and `gs` itself, sends `Tf`,
  `CS`, `cs`, `SC`, `SCN`, `sc`, `scn`, `BDC` to its own steps (`localStep`), and calls the
  kernel (`viaExec`) for the rest. Its only theorems are `stepR_good` and `stepR_oc_visible`.
  The kernel and the formal rule treat `gs` and `Do` as "change nothing".
* The review's bridge `stepR_eq_exec` is a real but partial tie (state exact for 61
  operators; for items only their number). Its proof is not in this repository.
* The review's `toScreen_eq_render` is **not** accepted: it leaves the display list
  existential, so almost any image satisfies the second conjunct.
* The review's `renderPage_dims` is sound. Beyond the review: the viewer calls
  `Glyph.renderDocPage` directly (`Shell/App/Viewer.lean:2871`), not `Api.renderPage`, so
  the statement belongs on `renderDocPage`.
* The corner lemmas `Geom.toScreen_corner_r0` … `r270` exist and fix the orientation, but
  are neither in `specs.csv` nor in `scripts/axioms.lean`.

**Decision (human):** wording only. No new proofs.

**Fixes:**

* `specs.csv`: the `step_iff_exec` row says "the operator kernel", names the ten operators
  the page runner handles itself and says no theorem ties the runner to the kernel. The
  `toScreen_eq` row says the theorem unfolds a definition and that the renderer's use of the
  matrix is not a theorem. The `renderPage_size` row says an empty image would satisfy it and
  that the viewer calls the renderer underneath. The `toPage_toScreen` row says the round trip
  does not fix which way a rotation turns.
* `docs/safety.md`: the C5 row says "interpreter kernel"; new proof gaps 7 (the page runner)
  and 8 (render size and orientation).
* `docs/comparison.md`, `docs/safedocs-comparison.md`: "interpreter kernel", with the caveat.
* `docs/api.md`: the anchoring recipe and the two table rows no longer say that a theorem
  ties `toScreen` to the renderer or pins the image size.
* `SafePdf/Api.lean` (docstring only): `toScreen_eq`.

**Not changed:** theorem statements, `scripts/axioms.lean`, `Plan.md`, `progress.md`.

**Checks:** `specs.csv` re-parsed (4 columns per row; the other rows are byte-identical).
`lake env lean SafePdf/Api.lean` passes. No build or gate run, by the standing agreement: one
docstring is the only Lean change.

**Left open:** safety.md proof gaps 7 and 8: a runner-to-kernel bridge, rules for the ten
intercepted operators and for forms, the rendered image's size on `renderDocPage`, and a
listed orientation theorem.
