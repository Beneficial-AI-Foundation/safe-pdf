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

## F1 — XFDF: export moved an off-page note, so re-importing the export duplicated it (fixed, task 13.41)

**Status: fixed** by task 13.41 (below, after the original report); the filter is gone.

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
* Filter (until task 13.41; lifted by `--findings`): `Xfdf.isF1` — a cycle whose only
  additions are point-anchored notes, in a store that holds a note with its icon box outside
  the page box (`offPageNote`), was counted as known.
* Possible fixes (for the owner of `SafePdf/Shell/App/Xfdf.lean`): clamp the anchor point on
  import as the export does, or export the unclamped point (a note's own position), or compare
  notes by clamped icon box in `importItems`' duplicate test.
* **Fix (task 13.41): export the stored box unchanged.** `Xfdf.exportRect` writes a
  point-anchored note's `rect` as the `Marks.noteSize` square whose upper-left corner is the
  note's own point, not moved into the page box; `readXfdf` reads that corner back, so the note
  returns at the same point and `importItems` finds it. Only the display is clamped
  (`Marks.Mark.iconBox`: the viewer's icon and the `/Rect` Save writes into the PDF). A note
  anchored to a selection keeps its clamped icon box as `rect` (its anchor travels in `coords`).
  The import is unchanged, so XFDF that other tools write imports exactly as before (the other
  fix, comparing clamped icon boxes in the duplicate test, would have needed page boxes at
  import and would have merged two distinct notes of a foreign file that clamp to the same box),
  and the exported `rect` is still a 20 × 20 icon box whose upper-left corner (the corner a
  `/Text` icon is drawn from) is the note's point; for a note the viewer creates by a click on
  the page that corner is on the page, only part of the icon may extend past the edge.
  `toXfdf` and `toXfdfSpec` share `markXml`, so they stay equal (the 13.28 `#guard`s now include a store of such notes,
  `edgeNotes`). Checks: `#guard`s in `Xfdf.lean` (right edge, bottom edge, corner and off-page
  notes round-trip, re-import adds nothing, `rect="600,380,620,400"` for a note at `(600, 400)`);
  `Tests/Xfdf.lean` section 1c (notes within 20 pt of the right and bottom edges through a
  file, and this finding's input: export → import into the same store adds nothing). The
  `xfdf` fuzz target counts any addition on re-import as a violation again (`isF1` and
  `offPageNote` removed): `scripts/fuzz.sh --target xfdf --iters 20000` (seed 20260101,
  which includes the iteration that first found F1): `import-export` ok=4676, violations=0,
  known=0, `failures=0`; `lake exe fuzz --target xfdf --replay
  Tests/Fuzz/findings/xfdf-offpage-note.xfdf`: no
  violation.

## F2 — `CMap.parse` was quadratic in the number of entries (fixed, task 13.39)

**Status: fixed** by task 13.39 (below, after the original report); the filter is gone.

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
* Filter (until task 13.39): the gating run capped CMap inputs at 32 KiB
  (`Fonts.cmapGateBytes`, about 2,400 entries, about 15 ms); `--findings` lifted the cap.
* **Fix (task 13.39).** `CMap.parseTokens` folds an accumulator (`Acc`) that conses each entry
  onto a reversed list and counts the entries for the cap; the lists are reversed once at the
  end. The old fold is kept as the specification `parseTokensSpec`, and `parseTokens_eq` proves
  the parser equal to it (plus the indexes of F3); `parse_entries_le_tokens` and
  `parse_entries_le_max` are unchanged. The gating cap is gone: CMap inputs go up to
  `--long-bytes`, and the replay decodes the whole input (it decoded 4,096 bytes before). Same
  inputs, compiled replay `lake exe fuzz --target fonts --replay FILE` (this sandbox, 2026-12-05):

  | `bfchar` entries | bytes | before (decode 4 KiB) | after (decode the whole input) |
  |---:|---:|---:|---:|
  | 16,000 | 229,129 | 741 ms | 24 ms |
  | 32,000 | 469,129 | 3,403 ms (over budget) | 51 ms |
  | 64,000 | 949,129 | abandoned after 7,561 ms | 101 ms |
  | 128,000 | 1,937,129 | abandoned after 13,350 ms | 219 ms |

  In the inspector (`inspect FILE text`, a Type0 font whose `/ToUnicode` holds `n` one-code
  `bfrange` sections, a page of 2,000 glyphs): 16,000 / 32,000 / 64,000 ranges 578 / 2,215 /
  10,595 ms before, 47 / 79 / 148 ms after. Scaling probe `cmap-entries` (`Tests/Scaling.lean`:
  `n` entries parsed and `n` codes decoded) is within the 3× rule.
* Still quadratic (not part of this finding): `CMap.buildTable` sorts the `bfchar` table with
  `Array.qsort`, whose Lomuto partition is quadratic when many entries share one source code
  (the same `bfchar` repeated: 8,000 / 16,000 / 32,000 copies 49 / 169 / 648 ms). Which of
  several entries of one code the binary search returns depends on that sort (the corpus has
  such a code: `arxiv-2412.19437.pdf`, `<40>` mapped twice, the second wins), so a faster sort
  must first fix that choice; left to a follow-up row.
  **Fixed by task 13.48:** the last entry of a code in file order wins (Decisions). `buildTable`
  inserts the entries in file order into a `Std.TreeMap` (a later insert overwrites) and lists
  it: one entry per code, `O(n log n)`; `binSearch_buildTable` / `parse_lookup_spec` prove the
  lookup equal to that rule. The same build made the 13.47 long-run worst case quadratic (the
  `sections` recipe: one `bfchar` repeated in its own section). Compiled replay
  (`--findings --replay`, this sandbox, 2026-12-05), before → after: `n` copies of one code in
  one block, 8,000 / 16,000 / 32,000 / 64,000: 42 / 152 / 531 / 2,114 ms → 8 / 17 / 37 / 74 ms;
  `sections` at 1 / 2 / 4 MiB: 570 / 2,105 / 7,921 ms → 80 / 170 / 335 ms; 120,000 distinct
  3-byte codes unchanged (about 200 ms). Scaling probes `cmap-duplicates`, `cmap-sections`.

## F3 — `CMap.lookup` scanned every `bfrange` per code (decoding was `O(codes × ranges)`; fixed, task 13.39)

**Status: fixed** by task 13.39 (below, after the original report); the filter is gone.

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
* Filter (until task 13.39): as F2 (CMap inputs at most 32 KiB), and the gating run decoded 512
  bytes, not 4096 (`Fonts.cmapGateDecode`); `--findings` restored both.
* Possible fixes (as reported): accumulate entries in reverse (or in an `Array`) with a counter
  for the cap (F2); sort the ranges once by their low bound and binary-search them, with the
  bound values precomputed (F3).
* **Fix (task 13.39).** `parse` builds a `RangeIndex`: each range's codes are a half-open key
  interval (`BfRange.keyIv`: code length and value; an array-form range ends at the end of its
  array, where the scan goes on to the next range), the bounds form a sorted grid, and a segment
  tree over the grid cells keeps the least range index covering each node. `CMap.lookup`
  binary-searches the code's cell and takes the least index on its path, `O(log n)`; the least
  index is the scan's first match, so overlapping ranges answer as before.
  `RangeIndex.find_build` proves the result equal to `ranges.findSome? (·.lookup c)` for every
  list (the binary search is checked, `cellOk`, not proved; a failed check scans), hence
  `lookup_eq_list` / `parse_lookup` against the old definition, kept as `lookupList`. The
  codespace scan per code is replaced by the distinct ranges of each length (`CsIndex`,
  `codeLen_eq_list`), and `CodeRange.matches` no longer measures the rest of the string per code
  (`matchesF`, `matchesF_eq`), which made splitting one long string quadratic once the whole
  input is decoded. Compiled replay, the whole input decoded (before: 4,096 bytes):

  | ranges (`bfrange-array`) | before | after |
  |---:|---:|---:|
  | 8,000 | 392 ms | 34 ms |
  | 16,000 | 1,130 ms | 68 ms |
  | 32,000 | 3,750 ms | 133 ms |
  | 64,000 | 14,197 ms (over budget) | 276 ms |
  | 128,000 | abandoned after 29,750 ms | 564 ms |

  Many identical codespace ranges that miss the text (`<8140> <9FFC>` repeated, then ASCII):
  4,000 copies 17,772 ms before (4 KiB decoded), 7 ms after; 64,000 copies 129 ms. A long page
  against a large map (`inspect FILE text`: 16,000 two-code ranges, 5,000 / 10,000 / 20,000
  glyphs spread over the map): 2,117 / 3,415 / 6,811 ms before, 62 / 79 / 113 ms after.
* Left: many *distinct* codespace ranges of one length are still tested one by one per code
  (they are per-byte rectangles; no index over them). Real CMaps have a handful; the fuzz
  recipes and repeated seed slices produce repetitions, which are kept once.

## F4 — `Save.build` was cubic in the number of marks on a page (fixed, task 13.40)

**Status: fixed** by task 13.40 (below, after the original report); the filter is gone.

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
* Filter (until task 13.40): in the gating run the `save` entry got at most 200 marks
  (`Writer.saveGateMarks`); `writeMarks` still got all of them (it is linear). `--findings`
  lifted the cap.
* **Fix (task 13.40).** `Save.normalize` and `Save.edits` look marks up in ordered trees built
  once (`Std.TreeMap`/`TreeSet`, `O(log n)` per lookup in the worst case; no hash maps): the
  comments through `Xfdf.CommentIndex` (task 13.28, exactly `Store.commentOf`), the colours of
  comment notes by `[comment id, page]` (`Save.commentColors`, first highlight in store
  order), the file's entries and the store's marks by id and note flag (`Save.kindKey`), and
  they collect the edit lists in arrays. The read-back on the same path got the same treatment:
  `Save.marksOf` pushes onto an array instead of appending to the end of a list per entry, and
  `Save.verify` indexes the read-back by id instead of filtering it per mark. The output is
  unchanged: the scan-based definitions are kept as `normalizeSpec`, `editsSpec`,
  `marksOfSpec` and `verifySpec`; `#guard`s in `Save.lean` compare both on ten stores × seven
  files (comments, older and empty newer notes on the same quads, two highlights over one
  quads, duplicate ids, a page out of range, directly stored entries, gone marks and comment
  ids), and the `writer` fuzz target compares them on every store of at most 64 marks
  (`Writer.specMismatch`, `Writer.verifyMismatch`; a difference is a violation). `verify`'s
  checks and messages are the same; C7 (output = bytes ++ update, strict reopen, marks read
  back) is checked by `build` as before.
* Compiled timings (scratch executable, Letter page of
  `Tests/golden/header/minimal-valid.pdf`, `n` marks on page 0 in groups of four — a
  highlight, its comment, a point note, free text; "second save" = the read-back store with
  every fifth mark recoloured, every fifth removed and every fifth retexted):

  | marks | `normalize` before | after | `Save.build` before | after | second save before | after |
  |---:|---:|---:|---:|---:|---:|---:|
  | 250 | 29.4 ms | 0.0 ms | 43.9 ms | 21.2 ms | 29.6 ms | 16.8 ms |
  | 500 | 188.1 ms | 0.1 ms | 233.6 ms | 35.4 ms | 163.8 ms | 33.4 ms |
  | 1,000 | 1,551.7 ms | 0.2 ms | 1,830.3 ms | 66.8 ms | 1,071.7 ms | 66.0 ms |
  | 2,000 | 13,960.9 ms | 0.4 ms | 14,811.9 ms | 136.1 ms | 8,973.5 ms | 144.6 ms |
  | 4,000 | > 240 s (killed) | 0.9 ms | > 240 s | 274.2 ms | — | 337.3 ms |

  `Save.edits` alone: 0.5 / 1.7 / 6.3 / 27.1 ms before, 0.3 / 0.5 / 1.1 / 2.3 / 4.8 ms after.
* Scaling probe `save-marks` (`Tests/Scaling.lean`, `Save.build` of `n` marks on one page in
  the same groups of four, `n ≤ 2048` so that `2n` stays within `Annot.maxAnnots`):
  `save-marks [Save.build] n=1024 t(n)=69.8 ms t(2n)=142.0 ms ratio=2.03 ok`.
* Cap: the `save` entry now gets up to `Annot.maxAnnots / 2` (2,048) marks, a cap kept only
  for F5 (a save's own annotations must stay within the readers' cap; task 13.42). Runs with
  the 200-mark cap lifted: `scripts/fuzz.sh` (smoke) `failures=0` (`writer`: 300 iterations);
  `FUZZ_LONG_TARGET_SECONDS=120 scripts/fuzz.sh long --target writer --recipe many-marks`:
  27 iterations, `save` ok=26 with stores of up to 2,048 marks on one page (two saves each in
  0.58–0.87 s), over-budget=0, violations=0, `failures=0`.
  A long run with `--seed 7` fails on the host `Tests/golden/pages/tree.pdf` in **both** entries
  (iteration 17: "page tree node 99 has an unexpected /Type"): not F4 but a separate writer
  problem — `Core.Write.Annots` numbers new objects from the trailer's `/Size` (11) up, and the
  host's page tree refers to the undefined object `99 0 R` (a dangling kid, skipped on open),
  so the 89th new object becomes a page-tree kid and the update no longer reopens strictly.
  `writeMarks` of 45 highlights on that host already reproduces it (44 do not); `Save.build`
  refuses such a save through its strict-reopen check. Left for a new task (owner of
  `SafePdf/Core/Write/`). **Fixed by task 13.44**: new objects are numbered from
  `Write.Incremental.firstNew` — `/Size` raised to one more than the highest object number the
  strict parser sees in the original (section keys, object-stream containers, trailer
  references, references in every object that fetches), so `tree.pdf` numbers from 100; theorem
  `Spec.Write.writeUpdate_fresh` (no new number is defined or referenced in the original).
  Regression tests in `Tests/WriteAnnots.lean` (`runFresh`: `tree.pdf` with 45 and 60
  highlights and a 45-highlight `Save.build`, synthetic hosts with dangling `500 0 R`,
  `700 0 R`, `900 0 R`). Runs after the fix: `FUZZ_LONG_TARGET_SECONDS=120 scripts/fuzz.sh long
  --target writer --seed 7`: 44 iterations, violations=0, over-budget=0, `failures=0` (the host
  list has grown since, so iteration 17 now draws `page-gen.pdf`, not `tree.pdf`); the same
  with the default seed: 28 iterations, `failures=0`; `scripts/fuzz.sh` (smoke) `failures=0`.

## F5 — the writer puts more annotations on a page than the readers read (fixed for new marks, task 13.42)

**Status: fixed** by task 13.42 for every page that is within the cap before the write (below,
after the original report); the filter is narrowed to hosts whose page is already above the cap.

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
* **Fix (task 13.42): refuse earlier, keep the readers' cap.** Rule A16 of
  `Core.Write.Annots`: `capProblem` counts, per page that gains annotations, the original
  `/Annots` list without the removed references plus the added dictionaries (popups included),
  and `writeMarks` / `writeEdits` refuse (`Error.limitExceeded .objects`) an update that would
  leave such a page above `Annot.maxAnnots`; a page that only loses annotations is never
  refused. Proved (`Spec.WriteCap.writeMarks_cap`, `writeEdits_cap`, `writeUpdate_capped`):
  after a successful write every page that gains annotations has at most `Annot.maxAnnots`
  elements as the strict parser reads it back, so every new reference lies in the readers'
  prefix. `Save.build` checks the plan first (`Write.Annots.editCapProblem`, message
  `capText`) and keeps its read-back check as the last line of defence. The Tk viewer refuses
  the add itself (highlight, note, text box, new drawing, an XFDF import as a whole) with a
  status-line message (`Viewer.capCheck`, `Marks.Store.overCap`, `Marks.capRefusal`), and so
  does the macOS C API (`FfiMarks.added`; the app already shows the error text). Limit: the
  viewers count the store's own annotations only — the worker's open-time facts carry no
  per-page `/Annots` count, so other programs' annotations on the page are not counted at add
  time (`Viewer.othersOn` is 0); a save past the cap on such a page is refused by `Save.build`.
  Tests: `Tests/WriteAnnots.lean` `runCap` (a page at 4,095 annotations accepts one highlight
  and refuses the next; `writeEdits` remove-one-add-one at the cap is written, add-two
  refused; `Save.build` one accepted, two refused with `capText`; `overCap` the same), guards in
  `SafePdf/Shell/App/Marks.lean`.
* **Filter now** (lifted by `--findings`): a mark that does not read back is counted as known
  only when its page held more than `Annot.maxAnnots` elements in the host **before** the write
  (`Writer.hostAnnots`), and a save refused with "is missing after the write" only on a host
  with such a page (`Writer.maxPageAnnots`) — writes the new check refuses are refusals, never
  counted as written. Elsewhere a mark that does not read back is a violation.
* Runs after the fix: `lake exe fuzz --target writer --long --recipe many-marks --long-bytes
  1024000 --seed 5 --findings --iters 30` (every filter lifted): violations=0, known=0,
  over-budget=0, `failures=0`; `writeMarks` refused 16 cases past the cap (`limit 16`), `save`
  refused them through its cap check. The same run with the cap check removed (A/B) has 3
  `writeMarks` and 4 `save` violations in its first 8 iterations ("does not read back", page
  with 9,165–18,370 annotations; "mark 4097 is missing after the write"). `scripts/fuzz.sh`
  (smoke): `writer` 300 iterations, violations=0, known=0, `failures=0`.

## F6 — `CMap.tokenize` was quadratic in the number of unterminated literal strings (fixed, task 13.47)

**Status: fixed** by task 13.47 (below, after the original report); the filter is gone.


* Target and entry point: `fonts` / `cmap` (`Tests/Fuzz/Fonts.lean`, `runCMap`). Found by task
  13.39's bounded long run once the CMap caps of F2/F3 were lifted (the 32 KiB cap had hidden
  it): `FUZZ_LONG_TARGET_SECONDS=600 scripts/fuzz.sh long --target fonts` abandoned two `cmap`
  calls, a seed slice ` stream(UNI_PA` repeated 80,000 times (1.1 MB, no result after 8.6 s,
  budget 4.3 s) and `try (Ad` repeated 599,186 times (4.2 MB, 26.6 s, budget 13.3 s).
* Input: no file; the shape is `begincmap 1 beginbfchar` followed by
  ` stream(UNI_PA` repeated `n` times. Compiled replay, the same before and after task 13.39:
  2,000 / 4,000 / 8,000 / 16,000 copies 115 / 467 / 1,882 ms (over budget) / abandoned after
  3.3 s. Doubling the copies multiplies the time by four.
* Cause (reading `SafePdf/Core/Font/CMap.lean` and `Core/Lex.lean`): every `(` starts a literal
  string; `Lex.next` scans it to the end of the input looking for the balancing `)` and reports
  `unterminatedString` at the string's **start**, and `CMap.tokenizeAux` resumes one byte
  later, so each unterminated `(` costs the rest of the input. Not every later `(` is
  unterminated too (in `((a)` the second string closes), so the tokenizer cannot simply skip to
  the end; an exact fix needs the depth profile of the first failed scan (the matching `)` of
  each later `(` is where that scan's depth returns to its value there), or a decision to drop
  the rest of the stream after an unterminated string (a behaviour change).
* Reach: every `/ToUnicode` and embedded CMap stream (`Core.Text`); bounded by
  `Limits.maxDecodedStreamBytes` and `maxTokens`, but a stream of a few MB of `(` takes minutes.
* Filter (lifted by `--findings`): a CMap input of more than 32 KiB with more than 64 `(` that
  have no later `)` (`Fonts.unmatchedOpen`, escapes ignored) is cut to its first 32 KiB and
  counted as known (`Fonts.f6Unmatched`, `Fonts.f6Bytes`).
* **Fix (task 13.47).** The end of the literal string whose body starts at position `x`
  (`Lex.litEnd bytes x 1`) depends on `x` alone, and `Lex.litEnd_add` gives it from the
  positions after `x` (a nested `(` closes first, then the scan goes on from there), so one
  backward pass fills a table of them (`Lex.LitTable.build`, `litEntry_eq`, `litBuild_inv`).
  `Lex.nextT` answers a `(` whose string a 32-step probe does not close from that table and
  reports an unterminated one at once; `nextT_eq` proves it equal to `Lex.next`. Callers switch
  to it (`Lex.nextA`) after their first unterminated string, so input without one never builds
  the table (one machine word per input byte). Affected callers, each with its equality theorem:
  `CMap.tokenize` (`tokenizeAuxT_eq`, `tokenize_eq_aux`); the content tokenizer, whose failed
  inline image dictionaries resume after `EI` (`BI ( EI` repeated was quadratic too:
  `inlineDictT_eq` with `ObjParse.parseObjTokT_eq`, `runKT_eq`, `run_eq_runK`); the unverified
  `objects` view's header scan, which skips one byte after a lexer error. Not affected:
  `lexAll` and the object parser stop at the first error; the content tokenizer ends the stream at
  a top-level unterminated string; the repair scan's failed attempts are capped by
  `Limits.maxRepairFailures`. Compiled timings (`CMap.tokenize`, F6 shape, 2,000 / 4,000 / 8,000
  / 16,000 / 64,000 copies): before 118 / 466 / 1,870 / 7,535 ms / not run; after 0 / 1 / 2 / 5 /
  19 ms. Scaling probe `unterminated-literals` (`Tests/Scaling.lean`).
