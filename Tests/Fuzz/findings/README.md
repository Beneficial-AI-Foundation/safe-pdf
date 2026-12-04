# Fuzz findings (task 13.7)

Inputs on which a fuzz target (`Tests/Fuzz/*.lean`) found a real problem: a crash, a call over
its linear budget, or a property violation. Library code is not changed by the fuzzing task; each
finding is minimised, kept here with a note, and excluded from the gating run by a narrow,
documented filter in its target, which counts it as `known` (`fuzz: KNOWN ...` line, `known=N` on
the entry point's summary line) instead of a failure. When the bug is fixed, remove the filter:
the gating run then fails on any recurrence. `--findings` lifts every filter; a file here is run
once with `lake exe fuzz --target fonts|xfdf [--findings] --replay FILE` (time, budget, outcome
per entry point). The CMap files are small demonstrators of a super-linear shape: the
over-budget sizes are the same recipe with more entries (tables below).

## F1 — XFDF: export moves an off-page note, so re-importing the export duplicates it

* Target and entry point: `xfdf` / `import-export` (`Tests/Fuzz/Xfdf.lean`, `cycle`).
* Input: [`xfdf-offpage-note.xfdf`](xfdf-offpage-note.xfdf) — one `<text>` note on page 0 whose
  `rect` (`700,100,720,120`) lies right of the Letter page box. First found with
  `lake exe fuzz --target xfdf --iters 300 --seed 20260101` (iteration 31: a `<text>` with
  `rect="-71.5, 12 ,63.25,25.25"`).
* What happens: `Xfdf.readXfdf` reads the note with a point anchor at the rect's upper-left
  corner `(700, 120)`. `Xfdf.toXfdf` writes a note's `rect` as its icon box **inside the page
  box** (`Marks.Mark.iconBox`, the documented export rule), i.e. `592,100,612,120`. Importing that
  export into the same store finds no mark with the same content (the point is now
  `(592, 120)`), so it adds a second note. Import → export → import is not idempotent for notes
  whose icon box is not inside the page box: left of or above the page, and also a note anchored
  **inside** the page within 20 pt of its right edge or of its bottom edge (checked: a `<text>`
  at `rect="600,380,620,400"` is exported at `592,380,612,400` and re-imported as a second
  note), which a click in the viewer near the page edge can create.
* Severity: low. The effect is a duplicate note after a round trip through XFDF into the same
  document; no crash and no data loss.
  The save into the PDF (`Save.build`) is not affected: its read-back compares icon boxes, which
  are clamped on both sides.
* Filter (lifted by `--findings`): `Xfdf.isF1` — a cycle whose only additions are point-anchored notes, in a store that
  holds a note with its icon box outside the page box (`offPageNote`), is counted as known.
* Possible fixes (for the owner of `SafePdf/Shell/App/Xfdf.lean`): clamp the anchor point on
  import as the export does, or export the unclamped point (a note's own position), or compare
  notes by clamped icon box in `importItems`' duplicate test.

## F2 — `CMap.parse` is quadratic in the number of entries

* Target and entry point: `fonts` / `cmap` (`Tests/Fuzz/Fonts.lean`, `runCMap`).
* Found by the long profile: `lake exe fuzz --long --seed 20260128 --target fonts` (before the
  filter) abandoned three `cmap` calls (4 MiB of `bfrange` arrays after 26.6 s, 1 MB of a
  repeated `<0000> <FFFF>` slice after 7.9 s, 2 MB of codespace ranges after 13.7 s; budgets
  13.3 s, 3.9 s and 6.9 s).
* Input: [`cmap-many-entries.cmap`](cmap-many-entries.cmap) (2,000 `bfchar` entries, 27 KB; the
  `bfchar` recipe of `Fonts.recipes`; larger ones are the same recipe with more entries).
  Measured with the compiled fuzzer, `lake exe fuzz --target fonts --findings --replay FILE`
  (parse, then a cheap decode; this sandbox, 2026-12-04):

  | `bfchar` entries | bytes | time | `bfrange` entries | bytes | time |
  |---:|---:|---:|---:|---:|---:|
  | 4,000 | 55,129 | 38 ms | 4,000 | 84,241 | 30 ms |
  | 8,000 | 111,129 | 165 ms | 8,000 | 168,241 | 144 ms |
  | 16,000 | 229,129 | 620 ms | 16,000 | 336,241 | 669 ms |
  | 32,000 | 469,129 | 2,966 ms (over its 2,374 ms budget) | | | |
  | 64,000 | 949,129 | abandoned after 7,560 ms (budget 3,780 ms) | | | |

  Doubling the entries multiplies the time by about four. At the cap `CMap.maxEntries` (2^17)
  the extrapolation is close to a minute for a ToUnicode stream of about 2 MB.
* Cause (reading `SafePdf/Core/Font/CMap.lean`): `addEntry` appends each entry at the end of a
  list (`m.codespace ++ [r]`, `m.chars ++ [(src, d)]`, `m.ranges ++ [r]`), and the cap test
  `m.entries < maxEntries` takes the lengths of the three lists, so entry `n` costs `O(n)`.
* Reach: `Core.Text` parses every font's `/ToUnicode` with `CMap.parse` (text extraction, the
  selection index, search).
* Filter: the gating run caps CMap inputs at 32 KiB (`Fonts.cmapGateBytes`, about 2,400
  entries, about 15 ms); `--findings` lifts the cap. Reproduce:
  `lake exe fuzz --target fonts --long --recipe bfchar --findings --iters 20` (over budget or
  abandoned on the large inputs).

## F3 — `CMap.lookup` scans every `bfrange` per code (decoding is `O(codes × ranges)`)

* Target and entry point: `fonts` / `cmap` (`runCMap` decodes the first bytes of the input with
  the CMap it parsed).
* Input: [`cmap-range-scan.cmap`](cmap-range-scan.cmap) (1,000 `bfrange` entries
  `<0000> <0002> [<0041> <0042> <0043>]`, 37 KB; the `bfrange-array` recipe). The replay decodes
  the first 4,096 bytes of the file (2,048 two-byte codes, none in any range) after parsing it.
  Compiled (`--findings --replay`), against the same number of `<0000> <FFFF>` ranges where the
  first range matches every code (so the difference is the scan):

  | ranges | scanning (`bfrange-array`) | first range matches (`bfrange`) | difference |
  |---:|---:|---:|---:|
  | 1,000 | 35 ms | 6 ms | 29 ms |
  | 2,000 | 63 ms | 10 ms | 53 ms |
  | 4,000 | 135 ms | 30 ms | 105 ms |
  | 8,000 | 342 ms | 144 ms | 198 ms |

  About 13 ns per code and range: linear in each, so the product of two input sizes (the shown
  text and the ToUnicode CMap). A page of 10,000 glyphs over a CMap of 2^17 ranges would take
  about 15 s in lookups alone (the interpreter, `lake env lean --run`, is about 50 times slower:
  0.9 µs per code and range).
* Cause: `CMap.lookup` tries the `bfchar` table by binary search, then
  `m.ranges.findSome? (·.lookup c)`, a linear scan in which each `BfRange.lookup` recomputes
  `beValue` of the range bounds; `CMap.codeLen` likewise scans every codespace range per code
  (`m.codespace.any`).
* Reach: `Core.Text` looks up every shown code in the font's ToUnicode CMap (`tu.bind
  (·.lookup c)`).
* Filter: as F2 (CMap inputs at most 32 KiB), and the gating run decodes 512 bytes, not 4096
  (`Fonts.cmapGateDecode`); `--findings` restores both.
* Possible fixes (for the owner of `SafePdf/Core/Font/CMap.lean`): accumulate entries in reverse
  (or in an `Array`) with a counter for the cap (F2); sort the ranges once by their low bound and
  binary-search them, with the bound values precomputed (F3).

## F4 — `Save.build` is cubic in the number of marks on a page

* Target and entry point: `writer` / `save` (`Tests/Fuzz/Writer.lean`, `runSave`).
* Found by the long profile: `lake exe fuzz --long --seed 20260128 --target writer` spent 27.9 s
  and 29.4 s in `save` on stores of 65,536 marks (before the filter), and only 6 iterations fit
  in 60 s.
* Input: no file (the writer target generates its marks): `--recipe many-marks` grows the
  number of marks, e.g. `lake exe fuzz --target writer --long --recipe many-marks --findings`.
  Isolated with highlights on page 0 of `Tests/golden/header/minimal-valid.pdf`, each a 50 × 12
  box (interpreted, `lake env lean --run`; the pieces of the save timed separately):

  | marks | `Save.build` | `Annots.writeMarks` | strict reopen | `Save.readMarks` |
  |---:|---:|---:|---:|---:|
  | 250 | 3,149 ms | 194 ms | 7 ms | 150 ms |
  | 500 | 22,894 ms | 354 ms | 13 ms | 285 ms |
  | 1,000 | 178,273 ms | 885 ms | 32 ms | 697 ms |

  Doubling the marks multiplies the save by about 7.5 (cubic), while the writer, the reopen and
  the read-back stay linear. Compiled, in the fuzzer (`--recipe many-marks --findings
  --long-bytes B`, random mark kinds on one-page hosts, `save` = two saves, the second after
  random edits): 250 marks 0.45–0.86 s, 500 marks 0.8–4.4 s, 1,000 marks 21.7–38.7 s (budgets
  about 4.4 s at 1,000 marks).
* Cause (reading `SafePdf/Shell/App/Save.lean` and `Marks.lean`): `Save.normalize` searches,
  for every mark, the highlights of the store (`hs.find?`) and computes `Store.commentOf` of each
  highlight on the same page, which filters the whole store (`Store.noteOn`): `O(n)` marks ×
  `O(n)` highlights × `O(n)` = `O(n³)` when the marks share a page. `Save.edits` adds `O(n²)`
  terms: `commentOf` per mark, `file.find?` per mark, and list appends (`adds ++ [c]`,
  `written ++ …`) per mark.
* Reach: the viewer's Save and Save As… (`Save.write` → `buildNow` → `build`) and the preview
  of edits (`Save.preview` → `edits`). A page with a few hundred highlights and notes (an
  annotated paper) already costs seconds.
* Filter: in the gating run the `save` entry gets at most 200 marks (`Writer.saveGateMarks`);
  `writeMarks` still gets all of them (it is linear). `--findings` lifts the cap.
* Possible fixes (for the owner of `SafePdf/Shell/App/Save.lean`): index the notes by
  `(page, quads)` once (as `Xfdf.CommentIndex` does for export, task 13.28) and use it in
  `normalize` and `edits`; build `adds` / `written` in reverse or as arrays; index `file` by id.

## F5 — the writer puts more annotations on a page than the readers read

* Target and entry point: `writer` / `writeMarks` (`Tests/Fuzz/Writer.lean`, `runWriteMarks`).
* Found by the long profile (`--recipe many-marks`, e.g.
  `lake exe fuzz --target writer --long --recipe many-marks --long-bytes 1024000 --seed 5
  --findings --iters 2`): `Core.Write.Annots.writeMarks` accepts 16,000 marks on page 0 (18,236
  `/Annots` elements with the popups), the result reopens strictly, but `Api.pageAnnotations`
  of that page lists only the first `Annot.maxAnnots` (4,096) elements, so marks from about
  the 3,600th on do not read back. No input file: the case is generated (any host with one page
  and more than 4,096 annotation dictionaries on it).
* Severity: low. The marks are in the file, but every reader of this code base
  (`Api.pageAnnotations`, the renderer's annotation pass, `Save.readMarks`) stops at 4,096 per
  page, so the viewer would not show them after reopening; `Save.build` refuses such a save
  through its read-back check (`mark N is missing after the write`) rather than writing it.
  The run-time C7 property "every written mark reads back" fails for `writeMarks` alone.
* Filter (lifted by `--findings`): a mark that does not read back on a page whose `/Annots`
  holds more than `Annot.maxAnnots` elements is counted as known (`Writer.annotsCount`).
* Possible fixes (owner of `SafePdf/Core/Write/`): refuse (`Error.limitExceeded`) an update that
  would leave a page with more than `Annot.maxAnnots` annotation references, so writer and
  readers share one cap.
