import Std.Data.HashSet
import Tests.Fuzz.Common
import SafePdf.Shell.App.Save

/-!
# Fuzz target `writer`: random marks on random goldens (Plan.md §4 S8/C7, §6 Phase 9, §7; task 13.7)

The run-time counterpart of C7 (an incremental update appends to the original bytes and the
result reopens strictly with the marks in it), checked on random marks written into random
host documents. Hosts: the seed PDFs (`Tests/golden`, `Tests/fixtures-write` including its
encrypted fixtures, `Tests/adversarial`) that open **strictly** and have a page.

* `writeMarks` — `Core.Write.Annots.writeMarks` with random Core marks (highlights, notes,
  free text, ink; quads and points inside, across and far outside the page; empty, long and
  non-ASCII texts; odd dates and authors; sometimes an invalid mark or a page out of range) and
  a random IV seed. **Property** when it returns bytes: (1) the output is the original followed
  by an update (`out.extract 0 n = bytes`, longer); (2) it reopens strictly (`Api.openBytes`
  with `allowRepair := false`, and `Core.Open.openFile` reports it not repaired); (3) every
  mark reads back: `Api.pageAnnotations` of its page lists an annotation with its `/NM`
  `safepdf-mark-ID` and its `/Subtype`. A refusal is fine (an invalid mark, a page out of
  range), except the writer's own self-check failure (`internal writer error`), which is a
  violation of C7.
* `save` — the viewer's save flow (`Shell.App.Save.build`) on a store of random shell marks
  within what the viewer creates (free text and ink in the palette colour `.yellow`, thickness
  1–20, opacity 0–100 %, recolouring only of highlights and notes),
  then, on the written file, a second save after random edits of the read-back store
  (recolour, new text, moves, removals, new strokes, new marks), so supersessions and removals
  (`writeEdits`) run too. **Property**: each save that returns bytes satisfies (1)–(2) above
  and its read-back (`Save.readMarks`) holds every mark of the store (`Save.verify`); a save
  refused with one of `build`'s own check failures (prefix, strict reopen, read-back) is a
  violation; other refusals (a protected document, a page out of range) are fine.

The size a budget scales with is the host document plus the marks (64 bytes per mark, 16 per
point, plus their texts; the Core marks for `writeMarks`, the shell marks for `save`): writing
and the strict re-parse are linear in both. With `--long`,
`10^3 ..` marks, or marks with long texts or many points, up to `--long-bytes` (`--recipe`
`many-marks`, `many-points`, `long-texts` picks one shape).

Findings (`Tests/Fuzz/findings/README.md`), left out of the gating run unless `--findings` is
given: F5 (the writer put more annotations on a page than the readers read). Since task 13.42
`writeMarks` and `Save.build` refuse an add that would leave a page above `Annot.maxAnnots`
(rule A16 of `Core.Write.Annots`: `Error.limitExceeded .objects`, `Write.Annots.capText`); such
a refusal is an outcome like any other refusal, never counted as written. F5 stays known only
for hosts that hold more than `Annot.maxAnnots` annotations on a page **before** any mark is
added (`hostAnnots`): a mark of such a page that does not read back, or a save refused because a
mark there is missing after the write. `save` still gets at most `saveGateMarks`
(`Annot.maxAnnots / 2`) marks, so that most saves stay within the cap and are written. F4 (`Save.build` was cubic in the marks of a page;
fixed by task 13.40) had capped `save` at 200 marks.

Task 13.40 also checks, on every store of at most `specMarks` marks, that the indexed save plan
(`Save.normalize`, `Save.edits` with and without additions, `Save.marksOf`, `Save.verify`)
equals its scan-based specification (`…Spec`): a difference is a violation.
Task 13.45 adds the store queries (`storeMismatch`: `Store.unsaved`, `changedSaved`,
`deletedSaved`, `dirty`, `isComment` on the generated, the read-back and the edited store) and
`Store.load` of the read-back marks (`loadMismatch`).
-/

namespace SafePdf.Fuzz.Writer

open SafePdf SafePdf.Fuzz SafePdf.Core
open SafePdf.Core.Raster.Geom (Pt Box)
open SafePdf.Shell.App
open SafePdf.Shell.App.Marks (Mark Color Store Kind Anchor)

/-- Limits of the writer target (the defaults). -/
def lim : Limits := Limits.default

/-- A host: its bytes and the opened document. -/
structure Host where
  /-- File name. -/
  file : String
  /-- Original bytes. -/
  bytes : ByteArray
  /-- The document (opened strictly). -/
  doc : Doc.Doc

/-- The hosts among the seed files. -/
def hostsOf (files : Array (System.FilePath × ByteArray)) : Array Host :=
  files.filterMap fun (p, b) =>
    if !looksPdf b then none else
    match Api.openBytes b { allowRepair := false } with
    | .ok d => if d.doc.pages.size > 0 then some ⟨p.fileName.getD "?", b, d.doc⟩ else none
    | .error _ => none

/-! ## Random values -/

/-- A random coordinate: inside a Letter page mostly, sometimes far outside or fractional. -/
def gCoord (g : Rng) : Rat × Rng :=
  let (k, g) := g.below 8
  match k with
  | 0 => let (n, g) := g.below 1000000000; ((n : Rat) * 1000, g)
  | 1 => let (n, g) := g.below 100000; (-(n : Rat), g)
  | 2 => let (n, g) := g.below 1000000; ((n : Rat) / 7919, g)
  | _ => let (n, g) := g.below 800; ((n : Rat), g)

/-- A random box. -/
def gBox (g : Rng) : Box × Rng :=
  let (a, g) := gCoord g; let (b, g) := gCoord g; let (w, g) := g.below 200; let (h, g) := g.below 40
  (⟨a, b, a + w, b + h⟩, g)

/-- A random point. -/
def gPt (g : Rng) : Pt × Rng := let (x, g) := gCoord g; let (y, g) := gCoord g; (⟨x, y⟩, g)

/-- A random text of about `n` characters. -/
def gText (g : Rng) (n : Nat) : String × Rng :=
  let (k, g) := g.below 6
  let unit := match k with
    | 0 => "a"
    | 1 => "ü✓ "
    | 2 => "(paren) \\back\\ "
    | 3 => "😀漢"
    | 4 => "line\n"
    | _ => "\u0000\u0007\r"
  let (m, g) := g.below (n + 1)
  (String.join (List.replicate (m / max 1 unit.length) unit), g)

/-- `n` random elements. -/
def gList {α : Type} (f : Rng → α × Rng) (g : Rng) (n : Nat) : List α × Rng :=
  let (xs, g) := (List.range n).foldl (init := ([], g)) fun (acc, g) _ =>
    let (x, g) := f g; (x :: acc, g)
  (xs.reverse, g)

/-- A random RGB. -/
def gRgb (g : Rng) : Marks.Rgb × Rng :=
  let (r, g) := g.below 256; let (gg, g) := g.below 256; let (b, g) := g.below 256; ((r, gg, b), g)

/-- A random shell mark kind; `pts` points and `txt` characters at most. -/
def gKind (g : Rng) (pts txt : Nat) : Kind × Rng :=
  let (k, g) := g.below 5
  match k with
  | 0 | 1 => let (n, g) := g.below (pts + 1); let (qs, g) := gList gBox g (max 1 n); (.highlight qs, g)
  | 2 =>
    let (t, g) := gText g txt
    let (a, g) := g.oneIn 2
    if a then let (p, g) := gPt g; (.note t (.point p), g)
    else let (n, g) := g.below (pts + 1); let (qs, g) := gList gBox g (max 1 n); (.note t (.quads qs none), g)
  | 3 =>
    let (t, g) := gText g txt; let (p, g) := gPt g; let (s, g) := g.pick #[1, 10, 72, 500] 10
    let (c, g) := gRgb g
    (.freeText t p s c, g)
  | _ =>
    let (n, g) := g.below 3
    let (ss, g) := gList (fun g => let (m, g) := g.below (pts + 1); gList gPt g (max 1 m)) g (n + 1)
    let (w, g) := g.pick #[1, 6, 20, 2] 1
    let (o, g) := g.pick #[100, 40, 0, 1] 100
    let (c, g) := gRgb g
    (.ink ss w o c, g)

/-- The measure of a shell mark (64 bytes plus 16 per point plus its text). -/
def markSize (m : Mark) : Nat :=
  64 + match m.kind with
    | .highlight qs => 16 * qs.length
    | .note t (.quads qs _) => 16 * qs.length + t.utf8ByteSize
    | .note t _ => t.utf8ByteSize
    | .freeText t .. => t.utf8ByteSize
    | .ink ss .. => 16 * (ss.map List.length).sum

/-- The measure of a Core mark (64 bytes plus 16 per point plus its texts). -/
def coreSize (m : Write.Annots.Mark) : Nat :=
  64 + 16 * (m.quads.length + (m.strokes.map List.length).sum) + m.contents.utf8ByteSize +
    m.author.utf8ByteSize + m.date.utf8ByteSize

/-- A store of `n` random marks on `pages` pages (a page out of range in about one case in eight). -/
def gStore (g : Rng) (s : Store) (n pages pts txt : Nat) : Store × Rng :=
  (List.range n).foldl (init := (s, g)) fun (s, g) _ =>
    let (p, g) := g.below pages
    let (bad, g) := g.oneIn (8 * n)  -- about one case in eight has a page out of range
    let (c, g) := g.pick Color.all.toArray .yellow
    let (k, g) := gKind g pts txt
    -- the viewer adds free text and ink in `.yellow` (their colour is the RGB of the kind)
    let c := match k with | .freeText .. | .ink .. => .yellow | _ => c
    ((s.add (if bad then pages else p) c k).1, g)

/-- Random edits of a read-back store (task 9.5g's supersessions and removals). -/
def gEdits (g : Rng) (s : Store) (pages : Nat) : Store × Rng :=
  s.marks.toList.foldl (init := (s, g)) fun (s, g) m =>
    let (k, g) := g.below 8
    match k with
    | 0 =>
      -- the viewer recolours highlights and notes from the palette, editors by RGB
      let (c, g) := g.pick Color.all.toArray .red
      (if m.isEditor then s else s.recolor m.id c, g)
    | 1 => let (t, g) := gText g 20; (s.setText m.id t, g)
    | 2 => (s.remove m.id, g)
    | 3 => let (dx, g) := g.below 50; (s.translate m.id (dx : Rat) 3, g)
    | 4 => let (st, g) := gList gPt g 3; (s.addStroke m.id st, g)
    | 5 => let (r, g) := gRgb g; (s.setRgb m.id r, g)
    | 6 => gStore g s 1 pages 2 10
    | _ => (s, g)

/-- Core marks from a shell store, as `Save.toCore` would build them, plus random extras. -/
def gCoreMarks (g : Rng) (n pages pts txt : Nat) : List Write.Annots.Mark × Rng :=
  let (ms, g) := (List.range n).foldl (init := ([], g)) fun (acc, g) i =>
    let (p, g) := g.below pages
    let (bad, g) := g.oneIn (8 * n)  -- about one case in eight has a page out of range
    let (k, g) := g.below 4
    let (qs, g) := gList (fun g => let (b, g) := gBox g
      (Write.Annots.Quad.ofBox b.llx b.lly b.urx b.ury, g)) g (if k == 0 then 1 + i % (pts + 1) else i % 2)
    let (r, g) := gBox g
    let (t, g) := gText g txt
    let (a, g) := gText g 8
    let (date, g) := g.pick #["D:20261204120000Z", "", "D:x)(\\", "D:2026"] ""
    let (op, g) := g.pick #[1, 1 / 2, 0] (1 : Rat)
    let (ss, g) := gList (fun g => let (m, g) := g.below (pts + 1)
      gList (fun g => let (p, g) := gPt g; ((p.x, p.y), g)) g (max 1 m)) g (if k == 3 then 1 else 0)
    let kind := match k with
      | 0 => Write.Annots.Kind.highlight
      | 1 => .note
      | 2 => .freeText
      | _ => .ink
    let m : Write.Annots.Mark :=
      { page := if bad then pages else p, kind, quads := qs, rect := ⟨r.llx, r.lly, r.urx, r.ury⟩,
        color := (1 / 2, 1, 0), opacity := op, contents := t, id := i + 1, date,
        author := a, strokes := ss, fontSize := 12, lineWidth := 2 }
    (m :: acc, g)
  (ms.reverse, g)

/-! ## Checks -/

/-- Checks (1) and (2): the output extends the original and reopens strictly. -/
def extendsAndReopens (orig out : ByteArray) : Except String Api.Document :=
  if !(orig.size < out.size && out.extract 0 orig.size == orig) then
    .error "output is not the original followed by an update"
  else match Open.openFile lim out with
    | .ok od =>
      if od.repaired then .error "output reopens only through the repair path"
      else match Api.openBytes out { allowRepair := false } with
        | .ok d => .ok d
        | .error e => .error s!"output does not reopen strictly: {e.message}"
    | .error e => .error s!"output does not reopen: {Api.Error.message (.pdf e)}"

/-- Subtype name of a Core mark kind. -/
def subtypeOf : Write.Annots.Kind → String
  | .highlight => "Highlight"
  | .note => "Text"
  | .freeText => "FreeText"
  | .ink => "Ink"

/-- The number of `/Annots` elements of page `i`. -/
def annotsCount (d : Api.Document) (i : Nat) : Nat :=
  match d.doc.pages[i]? with
  | none => 0
  | some p =>
    match Doc.Nav.fetchDict d.doc d.limits p.num p.gen with
    | none => 0
    | some pd => match Doc.Nav.getL d.doc d.limits pd "Annots" with
      | .array xs => xs.length
      | _ => 0

/-- The number of `/Annots` elements of page `i` of a host before any mark is added (task
13.42: F5 is known only on a page already above the cap). -/
def hostAnnots (doc : Doc.Doc) (i : Nat) : Nat :=
  match doc.pages[i]? with
  | none => 0
  | some p =>
    match Doc.Nav.fetchDict doc lim p.num p.gen with
    | none => 0
    | some pd => match Doc.Nav.getL doc lim pd "Annots" with
      | .array xs => xs.length
      | _ => 0

/-- The `writeMarks` entry. -/
def runWriteMarks (findings : Bool) (h : Host) (marks : List Write.Annots.Mark) (seed : ByteArray) :
    Outcome :=
  match Write.Annots.writeMarks lim h.doc marks seed with
  | .error e =>
    let msg := Api.Error.message (.pdf e)
    ⟨classify (.error e : Except Error Unit),
      if (msg.splitOn "internal writer error").length > 1 then some s!"writer self-check: {msg}"
      else none, none⟩
  | .ok out =>
    match extendsAndReopens h.bytes out with
    | .error why => ⟨0, some why, none⟩
    | .ok d =>
      -- each page's annotations read once (a lookup per mark would make this check quadratic)
      let pages := (marks.map (·.page)).eraseDups
      let seen : Std.HashSet (Nat × String × String) := pages.foldl (init := {}) fun acc p =>
        match Api.pageAnnotations d p with
        | .ok as => as.foldl (fun acc a => match a.name with
            | some n => acc.insert (p, n, a.subtype)
            | none => acc) acc
        | .error _ => acc
      let missing := marks.find? fun m =>
        !seen.contains (m.page, Write.Annots.nmOf m.id, subtypeOf m.kind)
      match missing with
      | none => ⟨0, none, none⟩
      | some m =>
        let why := s!"mark {m.id} ({subtypeOf m.kind}, page {m.page}) does not read back"
        let n := annotsCount d m.page
        let n0 := hostAnnots h.doc m.page
        -- finding F5 (task 13.42): known only when the host page was above the readers' cap
        -- before any mark was added; otherwise the cap check (rule A16) should have refused
        if !findings && Annot.maxAnnots < n0 then
          ⟨0, none, some s!"F5 (page {m.page} had {n0} > {Annot.maxAnnots} annotations before the write): {why}"⟩
        else ⟨0, some s!"{why} (page has {n} annotations, {n0} before the write)", none⟩

/-- Messages of `Save.build`'s own checks (a refusal with one of these is a violation). -/
def checkFailures : List String :=
  ["internal", "does not reopen strictly", "is missing after the write", "reads back differently",
   "is in the written file", "is still in the written file"]

/-- Stores of at most this many marks (and `specBytes` of marks) are also planned by the
scan-based definitions (task 13.40; they are cubic, so only small stores). -/
def specMarks : Nat := 64

/-- The mark bytes (`markSize`) up to which `specMismatch` runs. -/
def specBytes : Nat := 65536

/-- A save plan as text (edits, ids written, ids deleted), or its error. -/
def planText (p : Except String Save.Plan) : String :=
  match p with
  | .ok pl => s!"ok {reprStr pl.edits} {pl.written} {pl.gone}"
  | .error e => s!"error {e}"

/-- Task 13.40: the first difference between the indexed save plan of store `s` over `doc`
and its scan-based specification (`Save.normalizeSpec`, `Save.editsSpec` with and without
additions, `Save.marksOfSpec` of the file's entries); `none` when they agree or the store is
too large for the specification. -/
def specMismatch (doc : Doc.Doc) (s : Store) (date : String) : Option String :=
  if s.marks.size > specMarks || (s.marks.toList.map markSize).sum > specBytes then none
  else
    let file := Save.scan doc lim
    if reprStr (Save.normalize s) != reprStr (Save.normalizeSpec s) then
      some "Save.normalize differs from Save.normalizeSpec"
    else if reprStr (Save.marksOf file) != reprStr (Save.marksOfSpec file) then
      some "Save.marksOf differs from Save.marksOfSpec"
    else if [true, false].any fun a =>
        planText (Save.edits doc file s date a) != planText (Save.editsSpec doc file s date a) then
      some "Save.edits differs from Save.editsSpec"
    else none

/-- `Save.verify` and `Save.verifySpec` on the read-back `got` (task 13.40): the indexed check
must give the same answer as the scan-based one (also on the read-back doubled, so that the
"written twice" branch runs); `none` when they agree or the lists are too long for the
specification. -/
def verifyMismatch (box : Nat → Option Box) (want : List Mark) (fresh : List Nat)
    (got : List Mark) (gone : List Nat) : Option String :=
  if want.length > specMarks || got.length > 2 * specMarks then none
  else if Save.verify box want fresh got gone != Save.verifySpec box want fresh got gone ||
      Save.verify box want fresh (got ++ got) gone != Save.verifySpec box want fresh (got ++ got) gone then
    some "Save.verify differs from Save.verifySpec"
  else none

/-- Task 13.45: the first difference between the indexed store queries of `s` (`unsaved`,
`changedSaved`, `deletedSaved`, `dirty`, `isComment` of every mark) and their scan-based
specifications (`…Spec`); `none` when they agree or the store is too large for them. -/
def storeMismatch (s : Store) : Option String :=
  if s.marks.size > specMarks then none
  else if reprStr s.unsaved != reprStr s.unsavedSpec then
    some "Store.unsaved differs from Store.unsavedSpec"
  else if reprStr s.changedSaved != reprStr s.changedSavedSpec then
    some "Store.changedSaved differs from Store.changedSavedSpec"
  else if s.deletedSaved != s.deletedSavedSpec then
    some "Store.deletedSaved differs from Store.deletedSavedSpec"
  else if s.dirty != s.dirtySpec then some "Store.dirty differs from Store.dirtySpec"
  else if s.marks.any fun m => s.isComment m != s.isCommentSpec m then
    some "Store.isComment differs from Store.isCommentSpec"
  else none

/-- Task 13.45: whether `Store.load` of the read-back marks `ms` (also of `ms` followed by its
reverse, so that every id comes twice) differs from `Store.loadSpec`; `none` when they agree or
the list is too long for the specification. -/
def loadMismatch (ms : List Mark) : Option String :=
  if ms.length > specMarks then none
  else
    let text (s : Store) : String := s!"{reprStr s.marks} {s.nextId} {s.saved} {reprStr s.base}"
    if [ms, ms ++ ms.reverse].any fun l => text (Store.load l) != text (Store.loadSpec l) then
      some "Store.load differs from Store.loadSpec"
    else none

/-- One save: the property, and the written document (for a second save). -/
def saveOnce (orig : ByteArray) (doc : Doc.Doc) (s : Store) (date : String) (seed : ByteArray) :
    Except String (Option (ByteArray × Doc.Doc)) :=
  if let some why := specMismatch doc s date then .error why else
  match Save.build lim doc s date seed with
  | .error msg =>
    if checkFailures.any (fun f => (msg.splitOn f).length > 1) then .error s!"save refused by its check: {msg}"
    else .ok none
  | .ok (out, got, n) =>
    if n == 0 then
      if out == orig then .ok none else .error "nothing to write, but the bytes changed"
    else match extendsAndReopens orig out with
      | .error why => .error why
      | .ok d =>
        let back := Save.readMarks d.doc lim
        let want := Save.normalize s
        match Save.verify (Save.pageBox d.doc) want [] back with
        | some why => .error s!"read-back: {why} ({got.length} marks read)"
        | none =>
          match verifyMismatch (Save.pageBox d.doc) want (want.map (·.id)) back
              (s.marks.toList.map fun m => m.id + 1) with
          | some why => .error why
          | none => .ok (some (out, d.doc))

/-- The most `/Annots` elements on any page of a host. -/
def maxPageAnnots (doc : Doc.Doc) : Nat :=
  doc.pages.foldl (init := 0) fun acc p =>
    match Doc.Nav.fetchDict doc lim p.num p.gen with
    | none => acc
    | some pd => match Doc.Nav.getL doc lim pd "Annots" with
      | .array xs => max acc xs.length
      | _ => acc

/-- The `save` entry: a save, then a second save after edits of the read-back store.

Finding F5 (as in `runWriteMarks`): on a host that already has a page with more annotations
than the readers look at (`Annot.maxAnnots`) before any mark is added, `Save.build` correctly
refuses a save whose marks would not read back ("is missing after the write"); that refusal is
counted as known, not as a violation, unless `--findings`. A save that would leave a page above
the cap is refused by `Save.build`'s own cap check (task 13.42, `Write.Annots.capText`): a
refusal, not a write. -/
def runSave (findings : Bool) (h : Host) (s : Store) (g : Rng) (date : String) (seed : ByteArray) :
    Outcome :=
  if let some why := storeMismatch s then ⟨0, some why, none⟩ else
  match saveOnce h.bytes h.doc s date seed with
  | .error why =>
    let n := maxPageAnnots h.doc
    if !findings && Annot.maxAnnots < n && (why.splitOn "is missing after the write").length > 1 then
      ⟨0, none, some s!"F5 (a page of the host has {n} > {Annot.maxAnnots} annotations): {why}"⟩
    else ⟨0, some why, none⟩
  | .ok none => ⟨1, none, none⟩
  | .ok (some (out, doc2)) =>
    let back := Save.readMarks doc2 lim
    let s2 := Store.load back
    let (s3, _) := gEdits g s2 doc2.pages.size
    if let some why := (loadMismatch back).orElse fun _ =>
        (storeMismatch s2).orElse fun _ => storeMismatch s3 then
      ⟨0, some s!"second save: {why}", none⟩ else
    match saveOnce out doc2 s3 date seed with
    | .error why => ⟨0, some s!"second save: {why}", none⟩
    | .ok _ => ⟨0, none, none⟩

/-- Long-input shapes (`--recipe`). -/
def shapes : Array String := #["many-marks", "many-points", "long-texts"]

/-- Gating run: the `save` entry gets at most this many marks, half the readers' annotation cap
`Annot.maxAnnots`, so that a save's own annotations (at most one per mark: a comment note
becomes its highlight's popup; up to about an eighth more marks in the second save; plus the
host's own) mostly stay within what `Save.readMarks` reads on a page and the save is written;
past it `Save.build` refuses the save with its cap check (task 13.42), which is a refusal, not a
failure. `writeMarks` still gets all of them (and refuses past the cap). `--findings` lifts the
cap. (Until task 13.40 the cap was 200 marks, for F4: `Save.build`
was cubic in the marks of a page.) -/
def saveGateMarks : Nat := Annot.maxAnnots / 2

/-- One case. -/
def genCase (cfg : Config) (hosts : Array Host) (g : Rng) : Case × Rng :=
  let (hi, g) := g.below hosts.size
  let host? := hosts[hi]?
  let pages := (host?.map (·.doc.pages.size)).getD 1
  let (n, pts, txt, g) : Nat × Nat × Nat × Rng :=
    if cfg.long then
      let (k, g) := g.below 3
      let k := (cfg.recipe.bind fun r => shapes.findIdx? (· == r)).getD k
      let (r, g) := repCount g 64 cfg.longBytes
      match k with
      | 0 => (r, 2, 8, g)                       -- many marks
      | 1 => (3, r / 4 + 1, 8, g)               -- many points
      | _ => (3, 2, min (r * 64) cfg.longBytes / 3, g)   -- long texts
    else let (n, g) := g.below 8; (n + 1, 4, 40, g)
  let (s, g) := gStore g {} (if cfg.findings then n else min n saveGateMarks) pages pts txt
  let (cms, g) := gCoreMarks g n pages pts txt
  let (seed, g) := g.bytes 64
  let (date, g) := g.pick #["D:20261204120000Z", "D:19991231235959+01'00'", ""] ""
  let (g2, g) := g.next
  let storeSize := (s.marks.toList.map markSize).sum
  let coreMarksSize := (cms.map coreSize).sum
  let orig := (host?.map (·.bytes)).getD .empty
  let summary := s!"store {s.marks.size} marks; core {cms.length} marks; points {pts} text {txt}"
  let run (k : Nat) : Option Outcome :=
    host?.map fun h => match k with
      | 0 => runWriteMarks cfg.findings h cms seed
      | _ => runSave cfg.findings h s ⟨g2⟩ date seed
  ({ input := orig ++ summary.toUTF8, work := orig.size + max storeSize coreMarksSize,
     workOf := some fun k => orig.size + (if k == 0 then coreMarksSize else storeSize),
     desc := s!"host {(host?.map (·.file)).getD "-"} ({orig.size} bytes), {summary}", run }, g)

/-- Budgets (microseconds per KiB of host plus marks); see `docs/oss-fuzz.md`. -/
def budgetUs : Array Nat := #[20000, 40000]

/-- The `writer` target. -/
def target : Target where
  name := "writer"
  entries := #["writeMarks", "save"]
  budgetUs := budgetUs
  recipeNames := shapes
  seedDirs := ["Tests/golden", "Tests/fixtures-write", "Tests/adversarial"]
  load cfg files := do
    let hosts := hostsOf files
    IO.println s!"fuzz: [writer] hosts (strictly opening PDFs with a page)={hosts.size}"
    return genCase cfg hosts

end SafePdf.Fuzz.Writer
