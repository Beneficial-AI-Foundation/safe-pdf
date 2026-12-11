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

**Not changed:** the Lean theorems, `scripts/axioms.lean`, `Plan.md`, `progress.md`. No build
needed (documents only); `specs.csv` still parses with four columns in every row.
