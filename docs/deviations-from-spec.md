# Deviations from spec

## Purpose

Differential testing (Plan.md §7, item 1) compares our inspector with reference tools
(currently `qpdf --json=2` via `Tests/differential/objects.py`, run in the CI job
`differential-objects`). Plan.md §7.1 requires every disagreement to be triaged as one of:

- **our bug**: fix it in the code (and add a regression test). Not recorded here once
  fixed; the fix commit is the record.
- **their bug**: the reference tool is wrong per ISO 32000. Recorded here, and the
  comparator gets a narrowly scoped, commented exception that cites the entry.
- **spec ambiguity**: ISO 32000 permits more than one reading. Recorded here with the
  reading we chose and why.

Also recorded here: deliberate differences in normalization or scope (for example a
reference tool repairing a file we reject) that make a comparator ignore something.
Each comparator exception must point to an entry in this file; an exception without an
entry is a bug in the comparator.

## Entry template

```
### D-NNN: <short title>

- Classification: their bug | spec ambiguity | deliberate difference
- Found by: <comparator> on <corpus id or fixture>, <date>, CI run <link or id>
- Reference tool and version: <e.g. qpdf 11.9.0>
- Spec reference: ISO 32000-2:2020 §<section> (and -1:2008 §<section> if different)
- Observed: ours <value>, reference <value> (minimal reproduction if possible)
- Reading chosen and rationale: <...>
- Comparator handling: <none | exception in Tests/differential/<file>:<function>>
- Status: open | accepted | resolved (<commit>)
```

## Entries

### D-001: dangling-ref-null — reference to a free object

- Classification: deliberate difference (normalization of an object-level dump)
- Found by: `objects` comparator on arxiv-1303.5076, arxiv-1412.6980, arxiv-2010.11929
  (32 objects), 2026-11-18, CI run 44402582274
- Reference tool and version: qpdf from ubuntu-24.04 apt (11.x)
- Spec reference: ISO 32000-2:2020 §7.3.10 ("An indirect reference to an undefined
  object shall not be considered an error … it shall be treated as a reference to the
  null object")
- Observed: page dictionaries contain `/Group N 0 R` where object N is marked free in the
  cross-reference stream (e.g. arxiv-1412.6980: object 342 is xref type 0; page objects
  340, 375, … reference it). Ours prints `"/Group": "342 0 R"` (the syntactic value);
  qpdf resolves the reference to null and drops the key.
- Reading chosen and rationale: the object-level dump (Phase 1) reports syntax, not
  resolved values; resolution to null belongs to the document layer (Phase 4), which
  will treat such references as null per §7.3.10.
- Comparator handling: `Tests/differential/objects.py:diff` — a dictionary entry whose
  value on our side is a reference `N G R`, absent on the qpdf side, where qpdf has no
  object `N G` or lists it with value `null` (qpdf keeps free objects as `null` in its
  JSON — seen in CI run 44410513896), counts as a warning `dangling-ref-null`, not a disagreement.
- Status: accepted

### D-002: shared-or-cyclic-page-tree — a page-tree node reached twice

- Classification: deliberate difference (we reject what the reference tool repairs)
- Found by: `pages` comparator design (task 4.4) on the fixture
  `Tests/golden/pages/shared.pdf` / `Tests/differential/fixtures/pages_shared.*`,
  2026-11-19. Not observed on the 74-file corpus (every corpus file opens: 0 page-tree
  errors in a local run of the `pages` view).
- Reference tool and version: qpdf 11.x (behaviour from its documentation and source:
  a page object reached a second time in `/Kids` is replaced by a copy). Not yet
  confirmed by a CI run.
- Spec reference: ISO 32000-2:2020 §7.7.3.2 (the page tree is a tree: every page and
  intermediate node has exactly one `/Parent`).
- Observed: ours `reference cycle … page tree /Kids cycle` (`Core.Doc` rule W2: the page
  list must consist of distinct objects, which is what `ofOpen_pages_nodup` proves);
  qpdf lists the shared page twice (the second time as a new object).
- Reading chosen and rationale: a node with two parents violates §7.7.3.2; duplicating it
  would make two pages share one object (and its annotations, by identity), so the core
  rejects the file instead, the same way as a true `/Kids` cycle.
- Comparator handling: `Tests/differential/pages.py:compare` — when our `pages` view
  reports an error containing `reference cycle`, the file is classified `known` (not a
  disagreement), whatever qpdf lists; `run.py` counts it separately and prints it as
  `KNOWN`.
- Status: accepted

### D-003: repair-objstm-scope — what the repair path recovers from object streams

- Classification: deliberate difference (the repair path recovers less than the reference
  tool's reconstruction on some damaged files)
- Found by: design of repair rule R6 (task 12.7e) on the fixture `objStmBytes`
  (`SafePdf/Spec/RepairAgreeExt.lean`) and `Tests/adversarial/objstm-*.pdf`, 2026-11-23.
  Not observed by a comparator: every corpus file opens strictly, so the repair path is
  not exercised by the differential runs.
- Reference tool and version: qpdf 11.x (behaviour from its documentation: when the
  cross-reference data is unusable it reconstructs it by scanning, including object
  streams). Not yet confirmed by a CI run.
- Spec reference: ISO 32000-2:2020 §7.5.7 (object streams), §7.5.8 (cross-reference
  streams); the standard does not specify recovery of damaged files.
- Observed: after repair, our objects that live in object streams are recovered only from
  object streams that are **classic** objects (`N 0 obj`, found by the byte scan), whose
  header passes the strict check (exactly `/N` pairs, distinct numbers, increasing
  offsets), within the failure and decode budgets; a number with a classic object keeps it;
  when several object streams list a number, the newest (last in the file) wins. Not
  recovered: members of object streams of **encrypted** files (their data is encrypted and
  the decryption state is built after repair), and a catalog that lives in an object stream
  when the file has no `trailer` keyword (the repair trailer takes `/Root` from `trailer`
  dictionaries or classic `/Type /Catalog` objects only), so such a file fails to open
  where a reference tool may open it.
- Reading chosen and rationale: the repair path must stay total and bounded and must not
  invent structure; R6 reuses the strict object-stream decoder and adds nothing it cannot
  check. The two gaps are recorded for follow-up (notes in `RepairAgreeExt`'s module doc).
- Comparator handling: none.
- Status: open

### D-004: moved-note-anchors — where a moved note and a moved comment are stored

- Classification: deliberate difference (our writer's use of the annotation dictionaries for
  notes the reader can move; no comparator involved)
- Found by: design of Phase 16 (Decisions 16.1(a), 16.2; `SafePdf/Shell/App/Save.lean`
  `toCore`, `SafePdf/Shell/App/Marks.lean` `iconFromPopup`), 2026-12-04; checked with pdf.js
  in task 16.6 (`scripts/viewer-corpus.sh --pdfjs`, docs/viewer-corpus.md "Session with
  moved notes"), 2026-12-05. Acrobat and Okular not yet checked (the human's M16 check).
- Reference tool and version: pdf.js 4.10.38 (`scripts/pdfjs-annots.mjs`); MuPDF 1.25.1
  (`mutool`) and poppler 25.03.0 (`pdftoppm`) for the rendered icons.
- Spec reference: ISO 32000-2:2020 §12.5.6.4 (Text annotations), §12.5.6.10 (`/QuadPoints`
  of text markup annotations), §12.5.6.14 (Popup annotations: `/Rect` is where the popup
  window opens), §12.5.6.2 (`/Popup` of markup annotations).
- Observed:
  1. *A note on text* (a selection note) is a `/Text` annotation that keeps its anchor in
     `/QuadPoints` (rule A2 of `Core.Write.Annots`, since 9.5b; the key is not defined for
     `/Text`, so other readers ignore it) and whose `/Rect` is its icon box. Since Phase 16
     the reader can drag the icon away from the text: the `/Rect` then lies anywhere on the
     page, away from the `/QuadPoints`. Other readers show the icon at the `/Rect` (pdf.js
     4.10.38: `/Text` at the moved `/Rect`, icon pixels there in pdf.js, MuPDF and poppler)
     and know nothing of the tie to the text; only our viewers draw the dashed leader line
     from the icon to the first quad. Read back, the icon counts as moved when the `/Rect`'s
     upper-left corner is not within `Save.tol` of the default place right of the first quad.
  2. *A highlight's comment* has no icon of its own in the file (rule A3: `/Contents` and a
     `/Popup` on the highlight, as pdf.js writes it). Its moved place is stored as the
     **popup's `/Rect`**: a 14 × 14 box (`noteSize`), the dragged icon's box; unmoved, the
     popup's `/Rect` is the highlight's rect, as before Phase 16. The spec makes `/Rect` the
     place of the popup window, so other readers open the comment's popup there (pdf.js
     lists the `/Popup` with that `/Rect`); a reader that sizes the window from `/Rect` may
     open it 14 × 14 units small. They show the highlight itself unchanged.
  3. *Reading foreign files* (Decisions 16.2): only a popup `/Rect` of the icon's size
     (`noteSize` square within `placeTol`) other than the highlight's own rect counts as a
     moved comment icon (`Marks.iconFromPopup`). Popup windows that other tools write, e.g.
     Acrobat's 180 × 120 in the page margin (`612 595 792 715` in the Acrobat sample of
     `Tests/xfdf`), and every file before Phase 16 (popup = highlight rect) leave the comment's
     icon at its default place, right of the first quad; a foreign 14 × 14 popup would be
     read as a moved icon. XFDF uses the same rules for `<text rect>` and `<popup rect>`.
- Reading chosen and rationale: keeping the quads (instead of detaching a moved note to a
  point) keeps a moved comment the comment of its highlight (`Store.commentOf` compares quads
  only) and lets the shells draw the leader line; the popup is the only place the format
  offers for where a highlight's comment is shown, and it is where pdf.js and Acrobat open it,
  so other readers open the comment where the reader left its icon. The size rule keeps
  other tools' popup windows from pinning comments to the page margin.
- Comparator handling: none (no differential comparator covers annotations); the viewer
  corpus session's `--pdfjs` check asserts the pdf.js reading above.
- Status: accepted (Decisions 16.1(a), 16.2); the Acrobat / Okular look is the human's check
  for M16 (`Tests/fixtures-write/annots/moved-notes.pdf`).
