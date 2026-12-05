import SafePdf.Core.Write.Annots
import SafePdf.Spec.Write

/-!
# Writer and readers share one annotation cap (Plan.md §4 C7/S8, §6 Phase 9; task 13.42)

Every reader of this code base looks at the first `Core.Annot.maxAnnots` (4,096) elements of a
page's `/Annots` only (`Api.pageAnnotations`, the renderer's annotation pass,
`Shell.App.Save.readMarks`). Fuzz finding F5: `writeMarks` used to put more annotations than
that on a page, and the marks past the cap did not read back. Rule A16 of
`Core.Write.Annots`: `writeMarks` and `writeEdits` refuse an update that would leave a page
that gains annotations above the cap (`capProblem`).

**What is proved.** For the general writer (`writeUpdate_capped`): when `writeUpdate` returns
bytes and the cap check `capProblem` finds nothing, every page that gains annotations reopens
(strict parser, `Open.openFile`) with an annotation list (`Incremental.annotsOf`) of at most
`Annot.maxAnnots` elements, so the readers' prefix `take Annot.maxAnnots` is the whole list and
holds every new annotation reference. `writeMarks_cap` and `writeEdits_cap` state it for the
two entry points, which run the check themselves, so there it holds unconditionally;
`writeMarks_refused` / `writeEdits_refused`: when the check finds a page, the entry point
returns an error.

**What it does not say.** That a reader *parses* each reference into an annotation is the
existing C7 content (`Spec.Write.c7`: the new references fetch to exactly the written
dictionaries); this file adds only that no new reference is cut off by the readers' cap. The
readers resolve `/Annots` through their own fetch path (`Doc.Nav`), whose agreement with
`Incremental.annotsOf` on a strictly opened file is tested (`Tests/WriteAnnots.lean`, the
`writer` fuzz target), not proved here.
-/

namespace SafePdf.Spec.WriteCap

open SafePdf SafePdf.Core
open SafePdf.Core.Write.Incremental
open SafePdf.Core.Write.Annots (capProblem editCount buildEdits build writeMarks writeEdits
  EditSet)
open SafePdf.Spec.Write

-- The AES IV seed of the write: every theorem below holds for every seed.
variable {ivSeed : ByteArray}

/-- The readers' prefix of a list within the cap is the whole list. -/
theorem take_cap {α : Type} {xs : List α} (h : xs.length ≤ Annot.maxAnnots) :
    xs.take Annot.maxAnnots = xs :=
  List.take_of_length_le h

/-- **The cap check of one planned page** (rule A16): when `capProblem` finds nothing and the
page gains annotations, its new list `kept ++ refs` has at most `Annot.maxAnnots` elements. -/
theorem planned_page_cap {limits : Limits} {doc : Doc.Doc} {edits : Edits}
    {sups : List Supersede} {aux : List AuxStream} {p : Plan}
    (hp : planUpdate limits doc edits sups aux ivSeed = .ok p)
    (hc : capProblem limits doc edits = none) {pp : PagePlan} (hpp : pp ∈ p.pages)
    (hne : pp.annots ≠ []) :
    (pp.kept ++ pp.refs).length ≤ Annot.maxAnnots := by
  have hmap := planUpdate_edits hp
  have hmem : (pp.index, pp.removed, pp.annots.map Prod.snd) ∈
      edits.map (fun e => (e.index, refObjs e.remove, e.add)) := by
    rw [← hmap]
    exact List.mem_map_of_mem (f := fun pp : PagePlan => (pp.index, pp.removed, pp.annots.map Prod.snd)) hpp
  obtain ⟨pe, hpe, heq⟩ := List.mem_map.1 hmem
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hi, hr, ha⟩ := heq
  have hok := (planUpdate_page hp hpp).1
  obtain ⟨pg, hpg, hnum, hgen⟩ := hok.page
  have hcount : editCount limits doc pe = some (pp.kept.length + pp.annots.length) := by
    unfold editCount
    rw [hi, hpg]
    simp only
    rw [Doc.Doc.getObjectC_eq, hnum, hgen, hok.dict]
    simp only
    rw [Write.Incremental.annotItemsC_eq, hok.old]
    simp only [PagePlan.kept, hr, ha, List.length_map]
  have hadd : pe.add.isEmpty = false := by
    rw [ha]
    cases h : pp.annots with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  rw [Write.Annots.capProblem_eq] at hc
  have hnone := List.findSome?_eq_none_iff.1 hc pe hpe
  simp only [Write.Annots.capStep, hadd, hcount, Bool.false_eq_true, ite_false] at hnone
  have hle : pp.kept.length + pp.annots.length ≤ Annot.maxAnnots := by
    by_cases hle : pp.kept.length + pp.annots.length ≤ Annot.maxAnnots
    · exact hle
    · simp [hle] at hnone
  simpa [PagePlan.refs, List.length_append, List.length_map] using hle

/-- **The general writer within the readers' cap** (rule A16, task 13.42): when `writeUpdate`
returns bytes and the cap check `capProblem` finds nothing, the result reopens strictly and
every page that gains annotations has an annotation list of at most `Annot.maxAnnots`
elements, whose readers' prefix (`take Annot.maxAnnots`) is the whole list and so holds every
new annotation reference. -/
theorem writeUpdate_capped {limits : Limits} {doc : Doc.Doc} {edits : Edits}
    {sups : List Supersede} {aux : List AuxStream} {out : ByteArray}
    (h : writeUpdate limits doc edits sups aux ivSeed = .ok out)
    (hc : capProblem limits doc edits = none) :
    ∃ p d', planUpdate limits doc edits sups aux ivSeed = .ok p ∧
      Open.openFile limits out = .ok d' ∧ d'.repaired = false ∧
      ∀ pp ∈ p.pages, pp.annots ≠ [] →
        annotsOf d' limits pp.num pp.gen = .ok (pp.kept ++ pp.refs) ∧
        (pp.kept ++ pp.refs).length ≤ Annot.maxAnnots ∧
        (pp.kept ++ pp.refs).take Annot.maxAnnots = pp.kept ++ pp.refs ∧
        ∀ r ∈ pp.refs, r ∈ (pp.kept ++ pp.refs).take Annot.maxAnnots := by
  obtain ⟨p, d', hp, hd, hrep, _, hall⟩ := writeUpdate_annots h
  refine ⟨p, d', hp, hd, hrep, fun pp hpp hne => ?_⟩
  obtain ⟨hold, _, hnew, _, _, _⟩ := hall pp hpp
  have hle := planned_page_cap hp hc hpp hne
  have htake := take_cap hle
  refine ⟨hnew, hle, htake, fun r hr => ?_⟩
  rw [htake]
  exact List.mem_append_right _ hr

/-- **`writeMarks` within the readers' cap** (rule A16, task 13.42, fuzz finding F5): when
`writeMarks` returns bytes, the result reopens strictly, its plan's pages carry exactly the
built dictionaries (`build`), and on every page each new annotation reference lies within the
first `Annot.maxAnnots` elements of the page's annotation list as read back (which is the old
list followed by the new references, C7) — the readers' cap cuts off none of the marks. -/
theorem writeMarks_cap {limits : Limits} {doc : Doc.Doc} {marks : List Write.Annots.Mark}
    {out : ByteArray} (h : writeMarks limits doc marks ivSeed = .ok out) :
    ∃ ms aux p d', build doc marks = .ok (ms, aux) ∧
      capProblem limits doc (ms.map PageEdit.ofMarks) = none ∧
      plan limits doc ms aux ivSeed = .ok p ∧ Open.openFile limits out = .ok d' ∧
      d'.repaired = false ∧
      p.pages.map (fun pp => (pp.index, pp.annots.map Prod.snd)) = ms ∧
      ∀ pp ∈ p.pages,
        annotsOf doc.file limits pp.num pp.gen = .ok pp.old ∧
        annotsOf d' limits pp.num pp.gen = .ok (pp.old ++ pp.refs) ∧
        (pp.annots ≠ [] → (pp.old ++ pp.refs).length ≤ Annot.maxAnnots) ∧
        ∀ r ∈ pp.refs, r ∈ (pp.old ++ pp.refs).take Annot.maxAnnots := by
  rw [Write.Annots.writeMarks_eq] at h
  split at h
  · cases h
  · rename_i ms aux hb
    split at h
    · cases h
    · rename_i hc
      have hw : writeUpdate limits doc (ms.map PageEdit.ofMarks) [] aux ivSeed = .ok out := h
      obtain ⟨p, d', hp, hd, hrep, hm, hall⟩ := writeAnnots_annots h
      refine ⟨ms, aux, p, d', hb, hc, hp, hd, hrep, hm, fun pp hpp => ?_⟩
      obtain ⟨hold, hnew, _, _, _⟩ := hall pp hpp
      have hkept : pp.kept = pp.old := kept_of_removed_nil (plan_removed hp pp hpp)
      have hcap : pp.annots ≠ [] → (pp.old ++ pp.refs).length ≤ Annot.maxAnnots := by
        intro hne
        have := planned_page_cap (edits := ms.map PageEdit.ofMarks) hp hc hpp hne
        rwa [hkept] at this
      refine ⟨hold, hnew, hcap, fun r hr => ?_⟩
      have hne : pp.annots ≠ [] := by
        intro he
        simp [PagePlan.refs, he] at hr
      rw [take_cap (hcap hne)]
      exact List.mem_append_right _ hr

/-- **`writeMarks` refuses a page above the cap** (rule A16): when the cap check of the built
dictionaries finds a page, `writeMarks` returns an error (`Error.limitExceeded .objects`). -/
theorem writeMarks_refused {limits : Limits} {doc : Doc.Doc} {marks : List Write.Annots.Mark}
    {ms : Marks} {aux : List AuxStream} {q : Nat × Nat} (hb : build doc marks = .ok (ms, aux))
    (hc : capProblem limits doc (ms.map PageEdit.ofMarks) = some q) :
    writeMarks limits doc marks ivSeed = .error (.limitExceeded .objects) := by
  rw [Write.Annots.writeMarks_eq]
  rw [hb]
  simp only [hc]

/-- **`writeEdits` within the readers' cap** (rule A16, task 13.42): when `writeEdits` returns
bytes, the result reopens strictly and every page that gains annotations has an annotation
list of at most `Annot.maxAnnots` elements as read back, which holds every new annotation
reference within the readers' prefix. -/
theorem writeEdits_cap {limits : Limits} {doc : Doc.Doc} {e : EditSet} {out : ByteArray}
    (h : writeEdits limits doc e ivSeed = .ok out) :
    ∃ pes sups aux p d', buildEdits doc e = .ok (pes, sups, aux) ∧
      capProblem limits doc pes = none ∧
      planUpdate limits doc pes sups aux ivSeed = .ok p ∧
      Open.openFile limits out = .ok d' ∧ d'.repaired = false ∧
      ∀ pp ∈ p.pages, pp.annots ≠ [] →
        annotsOf d' limits pp.num pp.gen = .ok (pp.kept ++ pp.refs) ∧
        (pp.kept ++ pp.refs).length ≤ Annot.maxAnnots ∧
        ∀ r ∈ pp.refs, r ∈ (pp.kept ++ pp.refs).take Annot.maxAnnots := by
  rw [Write.Annots.writeEdits_eq] at h
  split at h
  · cases h
  · rename_i pes sups aux hb
    split at h
    · cases h
    · rename_i hc
      obtain ⟨p, d', hp, hd, hrep, hall⟩ := writeUpdate_capped h hc
      refine ⟨pes, sups, aux, p, d', hb, hc, hp, hd, hrep, fun pp hpp hne => ?_⟩
      obtain ⟨h1, h2, _, h4⟩ := hall pp hpp hne
      exact ⟨h1, h2, h4⟩

/-- **`writeEdits` refuses a page above the cap** (rule A16): when the cap check of the built
page edits finds a page, `writeEdits` returns an error (`Error.limitExceeded .objects`). -/
theorem writeEdits_refused {limits : Limits} {doc : Doc.Doc} {e : EditSet}
    {pes : Edits} {sups : List Supersede} {aux : List AuxStream} {q : Nat × Nat}
    (hb : buildEdits doc e = .ok (pes, sups, aux)) (hc : capProblem limits doc pes = some q) :
    writeEdits limits doc e ivSeed = .error (.limitExceeded .objects) := by
  rw [Write.Annots.writeEdits_eq]
  rw [hb]
  simp only [hc]

end SafePdf.Spec.WriteCap
