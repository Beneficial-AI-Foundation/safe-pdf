import SafePdf

/-!
# Adversarial regression suite (tasks 2.7, 13.5, 14.13)

Plan.md §5.2 (last line: "Bogk & Schöpl's crafted DoS file and mutations of it become
permanent regression tests"), §7 item 3 ("All must fail *fast and cleanly*"), §6 Phase 2 M2
("Bogk-style cyclic files all rejected in bounded time"), §6 Phase 13 M13 part 1 (the
long-structure files, last section).

For every `Tests/adversarial/*.pdf` except the long-structure files the suite runs the Phase 2
entry points:

* `Core.Xref.Chain.loadChain` (the `/Prev` chain),
* `Repair.repair` and `Repair.scanObjects` (the repair scan),
* `Core.Open.openFile` (strict, else repair, cycles final), `OpenDoc.getObject` of every
  scanned object when it opens, and `SafePdf.parse` (task 2.13:
  the M2 clause "Bogk-style cyclic files all rejected" is checked on these two, the entry
  points a viewer uses; the cyclic files must fail with `Error.cycle`, not open repaired),
* `parseIndirectAt` at every `N G obj` offset found by `scanObjects`, and `parseObjectAt`
  at the body of each such object,
* when the file opens: `interpret` (task 5.2b), every page's content run through
  `Core.Content.runBytes` with the page resources (forms expanded under the nesting fuel, the
  visited set, the operator and form-expansion caps), summarised as pages, forms expanded,
  operators executed, items, warnings and truncation; the form-recursion files must terminate
  with a warning, not an error;
* for `length-*` files, `Core.Xref.Length.parseIndirectResolved` at every such offset, with a
  lookup built from `Chain.mergeChain` of `loadChain`'s revisions, or (when `loadChain` fails,
  e.g. on xref streams before task 2.4) from the repaired section.

Every call is timed with `IO.monoNanosNow`; the result is matched on before the clock is read
again, so the measurement covers the whole (strict) evaluation. A call over `callBoundNs`
(2 s) or a file (or mutation variant) over `fileBoundNs` (5 s) in total fails the suite.
Outcomes are checked against the table `expectations` (one row per file × entry point); an
entry point without a row must only terminate within the bounds. A row that is never
exercised (e.g. the scan no longer finds the object it names) is a failure too.

## Mutations (Plan.md §5.2 "mutations of it")

A deterministic set derived from the cyclic files, all length-preserving unless noted:

* `xref-prev-cycle.pdf`, `xref-prev-self.pdf`: each `/Prev` digit incremented (mod 10), the
  `/Prev` values swapped, each `/Prev` pointed at every xref offset, every object header,
  offsets inside objects, the trailers, `startxref`, `0`, the end of input and beyond;
  `startxref` pointed at every xref offset; each `/Prev` blanked out; `%%EOF` deleted;
  truncation at 25/50/75 %. A variant in which `startxref` and every `/Prev` point at an
  xref table (and every table has a `/Prev`) has no terminating revision, so `loadChain`
  must fail with an `Error.cycle` "xref /Prev cycle", and so must `openFile` (no repair);
  for the others any result is accepted (bounded time only).
* `length-self-ref.pdf`: the `/Length 4 0 R` reference renumbered to `k 0 R` (`k = 1..9`) and
  `4 1 R`; `parseIndirectResolved` of object 4 must fail with `Error.cycle` "cyclic /Length"
  exactly when `k = 4`.

## Long-structure files (task 13.5; Plan.md §6 Phase 13, M13 part 1)

The files of `longFiles` (written by `generate.py`, see `Tests/adversarial/README.md`) are long
but well-formed structures: a 1,000,000-segment path (filled, and stroked: 13.46; stroked with a
shading and a tiling pattern: 13.56; dashed within and beyond the dash budget: 13.58), a
32,000-glyph stroked text run (13.51, 13.54), 100,000-key dictionaries (catalog and
inline image), 2,000 stacked clips, 10,000 full-page fills, and one file per super-linear probe
of the scaling suite (`Tests/Scaling.lean`): page-tree kids, revisions (each adding an object),
`/Font` (direct and indirect), `/XObject`, `/ExtGState` and `/ColorSpace` lookups, catalog
`/Dests` and `/Names /Dests` destinations, object-stream annotations, a flat outline, distinct
fonts, and unclosed brackets in content streams (13.29), 4,097 annotations alternating between
two over-share object streams (13.53), eight object streams over their window share (13.57;
`objstm-overshare.pdf`, kept in `Tests/adversarial-heavy` until 13.60 and 13.63 bounded the
writer's and the repair scan's decodes, moved back by 13.38), and number tokens longer than the
255-byte cap (13.61; 302 bytes in the page dictionary and in a content stream, and 4,000,002
bytes in a content stream). They skip the per-object entry points above and run, through the
public API, the stages
* `open`: `Api.openBytes` (summary: pages, repaired);
* `interpret`: every page's content through `Core.Content.runBytes` (`interpretDoc`);
* `text`: `Api.pageText` of every page; `render`: `Api.renderPage` of every page at 72 dpi;
* where the file is about them: `partial` (`Api.renderPagePartial`), `links` (`Api.pageLinks`),
  `outline` (`Api.outline`).
Each stage has an expected outcome and a **time budget** (one call, all pages), multiplied by
`SAFEPDF_TIME_SCALE`. `clip-stack.pdf`, `full-fills.pdf`, `long-path.pdf`, the six
`long-stroke*.pdf` and `long-stroked-text.pdf` end their render in `limitExceeded .renderWork`
(13.4b, 13.46, 13.54, 13.56, 13.58), all of them but `long-path.pdf` and `long-stroke.pdf` also
with the partial page; `long-number-box.pdf` does not open (the page object's 302-byte number is
`badNumber`, in the strict parser and in repair); everything else finishes.
`SAFEPDF_ADV_LONG_REPEAT=k` times each stage `k` times and checks the minimum.

**Budgets** = max(2 s, 4 × the local minimum of three runs, rounded up to a second). Measured
2026-12-05 (13.38) as the suite runs them, one call per stage in a fresh process, minimum of
three processes (release build, 8-core arm64 sandbox, other agents building, load 2–4), as
`stage min-ms/budget-ms`. Fresh processes rather than `SAFEPDF_ADV_LONG_REPEAT=3`: the
per-document caches make a repeated call much faster than the suite's single one
(`objstm-overshare.pdf` text 1.5 s, then 2 ms; `objstm-cache.pdf` text 0.97 s, then 0.49 s;
`objstm-redecode.pdf` text 0.67 s, then 0.35 s). The whole suite takes about 32 s here.

| File | Stages |
|---|---|
| `long-path.pdf` | open 0.14/2000 · interpret 475.8/2000 · text 459.0/2000 · render 499.2/2000 |
| `long-stroke.pdf` | open 0.20/2000 · interpret 458.0/2000 · text 462.9/2000 · render 514.0/3000 |
| `long-stroke-shading.pdf` | open 0.21/2000 · interpret 465.3/2000 · text 461.4/2000 · render 524.1/3000 · partial 524.6/3000 |
| `long-stroke-tiling.pdf` | open 0.20/2000 · interpret 455.0/2000 · text 459.4/2000 · render 517.3/3000 · partial 518.5/3000 |
| `long-stroke-dashed.pdf` | open 0.19/2000 · interpret 462.8/2000 · text 455.1/2000 · render 1310.3/6000 · partial 1313.3/6000 |
| `long-stroke-dashed-solid.pdf` | open 0.18/2000 · interpret 462.1/2000 · text 451.4/2000 · render 861.2/4000 · partial 865.5/4000 |
| `long-stroked-text.pdf` | open 0.19/2000 · interpret 0.48/2000 · text 161.0/2000 · render 465.0/2000 · partial 457.5/2000 |
| `wide-dict.pdf` | open 87.2/2000 · interpret 2.1/2000 · text 12.6/2000 · render 5.9/2000 |
| `wide-inline-dict.pdf` | open 0.16/2000 · interpret 106.9/2000 · text 106.7/2000 · render 117.0/2000 |
| `clip-stack.pdf` | open 0.17/2000 · interpret 6.0/2000 · text 6.0/2000 · render 650.4/3000 · partial 658.4/3000 |
| `full-fills.pdf` | open 0.15/2000 · interpret 15.8/2000 · text 16.1/2000 · render 152.7/2000 · partial 145.3/2000 |
| `page-tree-kids.pdf` | open 72.7/2000 · interpret 2.9/2000 · text 73.0/2000 · render 297.2/2000 |
| `many-revisions.pdf` | open 7.7/2000 · interpret 0.07/2000 · text 0.10/2000 · render 0.12/2000 |
| `lookups-font.pdf` | open 13.9/2000 · interpret 44.0/2000 · text 294.1/2000 · render 451.2/2000 |
| `lookups-font-indirect.pdf` | open 2.5/2000 · interpret 55.5/2000 · text 305.3/2000 · render 483.6/2000 |
| `lookups-xobject.pdf` | open 14.8/2000 · interpret 136.0/2000 · text 151.7/2000 · render 173.5/2000 |
| `lookups-extgstate.pdf` | open 16.5/2000 · interpret 74.0/2000 · text 91.8/2000 · render 126.1/2000 |
| `lookups-colorspace.pdf` | open 34.0/2000 · interpret 82.7/2000 · text 116.0/2000 · render 153.9/2000 |
| `distinct-fonts.pdf` | open 21.7/2000 · interpret 44.0/2000 · text 317.6/2000 · render 293.4/2000 |
| `dests-names.pdf` | open 35.8/2000 · interpret 1.2/2000 · text 28.6/2000 · render 22.2/2000 · links 23.3/2000 |
| `dests-name-tree.pdf` | open 2.4/2000 · interpret 0.12/2000 · text 29.9/2000 · render 23.6/2000 · links 38.2/2000 |
| `objstm-annots.pdf` | open 5.7/2000 · interpret 0.10/2000 · text 22.7/2000 · render 18.2/2000 · links 17.1/2000 |
| `objstm-pages.pdf` | open 20.3/2000 · interpret 0.72/2000 · text 18.1/2000 · render 73.9/2000 |
| `objstm-cache.pdf` | open 0.41/2000 · interpret 0.28/2000 · text 974.6/4000 · render 617.3/3000 |
| `objstm-redecode.pdf` | open 2.0/2000 · interpret 0.06/2000 · text 666.2/3000 · render 354.3/2000 · links 351.1/2000 |
| `objstm-overshare.pdf` | open 1.3/2000 · interpret 0.17/2000 · text 1496.8/6000 · render 2.0/2000 · links 1.2/2000 |
| `flat-outline.pdf` | open 5.2/2000 · interpret 0.30/2000 · text 1.5/2000 · render 0.16/2000 · outline 124.5/2000 |
| `unclosed-brackets.pdf` | open 0.15/2000 · interpret 163.4/2000 · text 160.9/2000 · render 162.2/2000 |
| `long-number-box.pdf` | open 0.02/2000 |
| `long-number-content.pdf` | open 0.02/2000 · interpret 0.01/2000 · text 0.01/2000 · render 0.05/2000 |
| `long-number-huge.pdf` | open 0.03/2000 · interpret 3.9/2000 · text 3.8/2000 · render 3.8/2000 |

13.38 restored the sizes 13.5 had cut while the paths were quadratic: `lookups-font-indirect.pdf`
1,000 → 30,000 lookups (13.5: interpret 422 ms at 1,000), `dests-names.pdf` 1,000 → 4,096 links
(the `Core.Annot.maxAnnots` a page is read for; text 3,861 ms at 1,000 before 13.37),
`dests-name-tree.pdf` 1,000 → 4,096 links into 10,000 → 30,000 names (links 3,692 ms at 1,000
into 10,000), `page-tree-kids.pdf` object streams of 100 → 1,000 members (text 3,248 ms, render
3,444 ms with 100 before 13.37), `distinct-fonts.pdf` 10,000 → 30,000 fonts (text 2,159 ms at
10,000 before 13.37); every budget is now at most 6 s.

The inspector (`inspect --view V file`, wall clock with process start, min of three; measured by
13.5 on 2026-12-04, before 13.33, 13.36 and 13.37, not re-measured by 13.38) stayed within the
budgets of that time for every file and view (`summary`, `objects`, `pages`,
`outline`, `ops`, `text`, `raster`; all exit 0). The slowest: `long-path.pdf` raster 60.0 s
(render work limit reported; 0.5 s since 13.36), `page-tree-kids.pdf` text 3.8 s / raster 5.6 s,
`objstm-annots.pdf` text 5.7 s / raster 5.5 s, `distinct-fonts.pdf` text 3.8 s / raster 4.7 s,
`dests-names.pdf` text 4.3 s / raster 3.8 s; every other view of every file is under 1.4 s.

**Findings** (of 13.5 and later tasks; the budgets document the current behaviour, which is
bounded):
* `long-path.pdf` (render), **fixed by 13.36**: one fill of n segments cost 1.05 s at
  n = 62,000, 2.48 s at 125,000, 8.2 s at 250,000 (already `renderWork`) and 63–69 s at
  1,000,000 before `limitExceeded .renderWork`. Causes: the active-edge filler fell back to
  `Array.mergeSort` on almost every sample row (the zig-zag's edge copies cross each other, far
  beyond the insertion sort's swap budget), and a fill was rasterized in full before the page
  noticed it was over its allowance. Now a stable radix sort is the fallback and a fill whose
  counted work exceeds what is left of the allowance is not rasterized
  (`Fill.fillEdgesCountedR`). Inspector, 72 dpi, min of 3, before → after: 62,000 segments
  0.99 → 0.50 s, 125,000 2.36 → 1.34 s (both complete), 250,000 9.07 → 0.12 s, 500,000
  25.2 → 0.24 s, 1,000,000 59.9 → 0.50 s (all three `renderWork`).
* `long-stroke.pdf` (render), **fixed by 13.46**: the same zig-zag stroked; the fill of the
  stroke outline was not charged to the allowance, so every size rendered in full and reported
  success. Now the outline's fill is charged and skipped when it alone exceeds what is left
  (`Clip.strokeFill`). Inspector, 72 dpi, before → after: 31,000 segments 0.64 → 0.59 s,
  62,000 1.52 → 1.47 s (both complete: 26.3M and 51.7M counted steps, within the 62.0M
  allowance), 125,000 3.11 → 0.12 s, 250,000 6.21 → 0.23 s, 500,000 14.0 → 0.46 s, 1,000,000
  35.6 → 0.92 s (all four now `renderWork`).
* `long-stroked-text.pdf` (render), **fixed by 13.54** (found by 13.51): one `1 Tr` run of
  overlapping 700-pt glyphs. 13.51 charged the fill of the stroke outline, but the stroker still
  built the whole outline first, so memory grew with the run. Now the outline is built against
  what is left of the allowance and stops early (`Stroke.strokeDPathC`, at most
  `room / S + 3·polyCap` edges held), and a solid path's subpaths are flattened one at a time.
  Inspector `raster`, 72 dpi, peak RSS / wall clock, before → after: 32,000 glyphs 1.42 GB /
  1.47 s → 251 MB / 0.47 s; 125,000 glyphs 5.47 GB / 5.67 s → 284 MB / 0.69 s; 250,000 glyphs
  10.9 GB / 11.2 s → 329 MB / 0.98 s (all `renderWork`). The remaining growth is the run's
  device path (at most `Glyph.maxRunSegs` segments). A `0 Tr` run of 64,000 glyphs (its fill
  group now cut by `Fill.fillEdgesCountedR`): 2.71 s / 527 MB → 0.25 s / 222 MB.
  `long-stroke.pdf`: 0.92 s / 750 MB → 0.70 s / 479 MB (its single 10⁶-segment subpath is
  still flattened and given its chords whole before the stroke starts).
* *Fixed by 13.33.* Indirect `/Font` category dictionary (`/Resources << /Font 6 0 R >>`,
  `lookups-font-indirect.pdf`): n `Tf` lookups were quadratic in `interpret`, `text` and `render`
  (0.50 / 2.06 / 7.7 s at n = 1,000 / 2,000 / 4,000; 30,000 did not finish in 6 minutes). With
  the frame's category cache 30,000 lookups take interpret 56 ms, text 305 ms, render 484 ms,
  as the direct dictionary (`lookups-font.pdf`: 44 / 294 / 451 ms).
* *Fixed by 13.37.* Annotations in object streams, `text` (annotations included) and `render`:
  every annotation fetch cost about the decode of its whole container (the content runner's
  `Text.docSource` fetched with the uncached `OpenDoc.getObject`). 4,000 links all in one
  container took 12 s, a pass over 7,500 pages in one container 34 s. `Text.docSource` now
  fetches through the document's container cache (`Doc.getObjectC`, task 13.25), so each
  container is decoded once per document: `objstm-annots.pdf` (all 5,000 members in one
  stream) and `objstm-pages.pdf` (7,500 pages in one stream) are budgeted at 2 s.
* *Fixed by 13.53.* Annotations in object streams over their share of the document's cache
  (`objstm-redecode.pdf`: two containers of 40 MiB decoded, each over its 32 MiB share of
  `Limits.maxCachedObjStmBytes`, annotations alternating between them): 13.43 dropped such a
  container from the cache, so every annotation fetch decoded 40 MiB again — inspector `text`
  663 s, `raster` 647 s, `pages` (links) 632 s (0.15 s per fetch). Each call (`Text.docSource`,
  `Api.pageAnnotations`, `Nav.pageLinks`, `Nav.outline`) now runs on `Doc.withWindow`, a copy of
  the document with a fresh call window that keeps each container within its share of
  `Limits.maxDecodedTotalBytes` (512 MiB here) for the call: text, render and links decode each
  container once per call (0.33 s each; inspector `text`, `raster`, `pages` 0.64–0.66 s; the
  writer's `firstNew` pass and the viewer's `Save.scan` likewise, found by the writer fuzzer). A
  container whose cost exceeds its window share `maxDecodedTotalBytes / N` (`N` containers in
  the file, so more than 1 GiB decoded among them at the defaults, e.g. eight containers of
  130 MiB) was still decoded at each fetch (fixed by 13.57, next item).
* *Fixed by 13.57.* Object streams over their window share (`objstm-overshare.pdf`: eight
  containers of 130 MiB decoded, over the 128 MiB share of each): every fetch decoded 130 MiB
  (0.5 s; the first from a container 1.2 s) — inspector `text` 56 s, `raster` 30 s, `pages` over
  180 s, `Api.pageAnnotations` and `Api.pageLinks` about 34 minutes (4,096 fetches). The viewer
  paths (`Doc.getObjectV`: navigation, text, rendering, annotations) now decode a container
  under its share of the call's decode budget (`Doc.shareLimits`: 96 MiB here), so every decode
  fits its window slot and a call decodes each container at most once (plus once per document
  for the document's own table); here each decode stops at 96 MiB with `limitExceeded`, the
  members read as fetch errors, and text, render and links take about 1.5 s on a fresh document
  (inspector 1.6 s each), then milliseconds (the failures are kept per document). The nested
  entry points of a call share one window (`Doc.withWindow` keeps an open one), so a render no
  longer opens one per `Text.docSource`.
* *No longer reproduces (13.38).* `Api.pageLinks` with string-named destinations
  (`dests-name-tree.pdf`): 13.5 measured one name-tree walk per link, 4,096 links into trees of
  7,500 / 15,000 / 30,000 names taking 10 / 21 / 42 s. On the 13.38 tree 4,096 links into
  30,000 names take 38 ms.
* *No longer reproduces (13.38).* `distinct-fonts.pdf`: 13.5 measured about 0.2 ms (text) and
  0.4 ms (render) per distinct font (20,000 fonts: 4.0 s and 7.8 s); 30,000 fonts now take
  text 318 ms, render 293 ms (about 0.01 ms per font).

## Signature attacks (task 14.13; Plan.md §6 Phase 14, M14 part 2)

The `sig-*.pdf` files (`sigFiles`; written by `generate.py`, signed in pure Python with fixed
test keys, see `Tests/adversarial/README.md` "Signature attacks") are run through
`Api.verifySignatures` with the anchor `sig-root.der` at 2026-12-05 12:00:00Z: signature
wrapping (USF: `/Contents` or `/ByteRange` missing, empty, null, of the wrong type; ISA: a later
revision replaces content; SWA: objects inside the `/Contents` hole, the signature dictionary
re-declared), shadow attacks (hide, hide through the xref, replace, hide-and-replace, the
trailer's `/Root` swapped to a document already in the signed revision), incremental tampering
(annotation, form field value, page content, through an xref stream, in place, two updates),
ByteRange tricks (gap not the `/Contents` token, overlapping, negative, extra ranges, wrong
start, past the end, prefix ending mid-revision or at a fake `%%EOF`, bytes after the final
`%%EOF`, an indirect ByteRange redefined later), certificate tricks (expired, not yet valid,
keyUsage without signing bits, serverAuth EKU, self-signed signer, a fake root with the
anchor's name, a non-CA intermediate, a certificate signature labelled with the wrong
algorithm, an SPKI labelled RSA around an EC point), SignerInfo algorithm confusion both ways,
and CMS attribute mismatches (messageDigest, an altered signed attribute, contentType,
eContentType, no messageDigest, digestAlgorithm, ESS certificate hash, a swapped key). Each row
checks the exact summary text (or, for the two files that do not open strictly, the error), the
coverage with the exact change list where there is one (for the shadow and ISA files: the
objects that reveal the hidden content), the parts behind the verdict, "revocation not checked",
**flagged** (`sigFlagged`: anything but "covers the whole document" and "later revisions change
no objects"; the two controls must not be flagged), and a budget of 300 ms per call (times
`SAFEPDF_TIME_SCALE`; each call takes about 5–40 ms here).

**Findings** (rows with a `gap`: the current verdict is recorded and must stay unflagged until
fixed, then the row is updated). Both findings of 14.13 are fixed, every file is flagged with
its reason:
* `sig-shadow-root-swap.pdf` (fixed by 14.19): the update changes only the trailer's `/Root`
  (to catalog 11 of a second document, objects 11–14, already in the signed revision), so no
  object value differs; the trailer change list (`/Root`, `/Encrypt`, `/Info`) reports
  `trailer /Root: 1 0 R → 11 0 R` and the verdict is "valid, trailer /Root changed after
  signing".
* `sig-isa-stale-startxref.pdf` (fixed by 14.20): after the signed revision's `%%EOF` come an
  incremental update (object 8, an xref section, a trailer with `/Prev`) and a final
  `startxref` pointing at the signed revision's xref: the strict reader displays the signed
  revision, but a reader that scans for objects shows the update. The 215 bytes after the
  covered end are now reported: "valid, but 215 bytes after the signed revision are not
  displayed". (Bytes after the final `%%EOF` are refused by the strict open,
  `sig-br-trailing-junk.pdf`: no verdict, shown as "not verified".)

Paths are relative to the current directory: run `lake exe tests` from the repo root.
-/

namespace SafePdf.Tests.Adversarial

open SafePdf SafePdf.Core.Xref

/-- Directory of the adversarial corpus. -/
def advDir : System.FilePath := "Tests" / "adversarial"

/-- Bound on a single entry-point call, in nanoseconds (2 s). -/
def callBoundNs : Nat := 2000000000

/-- Bound on all calls for one file or one mutation variant, in nanoseconds (5 s). -/
def fileBoundNs : Nat := 5000000000

/-- Multiplier for the two wall-clock bounds above: `SAFEPDF_TIME_SCALE` (a whole number, default 1).
Slower or shared machines set it, e.g. VeriLib's release builders through
`packaging/linux/build-release.sh`, so that timing noise there does not fail the suite. -/
def timeScale : IO Nat := do
  match (← IO.getEnv "SAFEPDF_TIME_SCALE") with
  | some s => return max 1 (s.toNat?.getD 1)
  | none => return 1

/-! ## Rendering results -/

/-- An error as one line. -/
def errS : Error → String
  | .malformed o m => s!"malformed@{o}: {m}"
  | .limitExceeded k => s!"limitExceeded {reprStr k}"
  | .unsupported w => s!"unsupported: {w}"
  | .cycle o w => s!"cycle@{o}: {w}"
  | .encryption w => s!"encryption: {w}"

/-- An xref entry, compactly. -/
def entS : XrefEntry → String
  | .free n g => s!"f{n}/{g}"
  | .inUse o g => s!"@{o}/{g}"
  | .compressed s i => s!"c{s}#{i}"

/-- The entries of a section, compactly. -/
def entriesS (es : List (Nat × XrefEntry)) : String :=
  ",".intercalate (es.map fun (n, e) => s!"{n}:{entS e}")

/-- Summary of a `loadChain` result: revision offsets and the merged entries. -/
def chainS (revs : List Chain.Revision) : String :=
  s!"revs={revs.map Chain.Revision.offset} entries={entriesS (Chain.mergeChain revs).entries}"

/-- Summary of a `repair` result: the entries and the trailer root. -/
def repairS (r : XrefSection × Trailer) : String :=
  s!"entries={entriesS r.1.entries} root={r.2.root?}"

/-- Summary of an opened document: how it was opened and its size. -/
def openS (d : Core.Open.OpenDoc) : String :=
  s!"{if d.repaired then "repaired" else "strict"} revs={d.revisions} objects={d.objectCount}"

/-- Summary of a parsed document. -/
def docS (d : Document) : String :=
  s!"{if d.repaired then "repaired" else "strict"} root={d.root}"

/-- Summary of an indirect-object parse. -/
def indS (r : IndirectObject × Nat) : String :=
  s!"obj {r.1.num} {r.1.gen} end {r.2}"

/-- `true` iff `sub` (non-empty) occurs in `s`. -/
def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Nanoseconds as milliseconds with three decimals. -/
def fmtMs (ns : Nat) : String :=
  let us := ns / 1000
  let frac := toString (us % 1000)
  s!"{us / 1000}.{"".pushn '0' (3 - frac.length)}{frac} ms"

/-! ## Expectations -/

/-- The expected outcome of one entry point on one input. -/
inductive Expect where
  /-- Success, any value. -/
  | ok
  /-- Success with exactly this summary. -/
  | okEq (summary : String)
  /-- Any error. -/
  | err
  /-- An error whose rendering contains this text. -/
  | errMsg (sub : String)
  /-- `Error.limitExceeded` of this kind. -/
  | errLimit (k : LimitKind)
  /-- `Error.cycle` whose rendering contains this text (task 2.13). -/
  | errCycle (sub : String)
  /-- Any result: only termination within the time bounds is checked. -/
  | any

/-- Human-readable expectation. -/
def Expect.describe : Expect → String
  | .ok => "ok"
  | .okEq s => s!"ok {s}"
  | .err => "any error"
  | .errMsg s => s!"error containing \"{s}\""
  | .errLimit k => s!"limitExceeded {reprStr k}"
  | .errCycle s => s!"cycle error containing \"{s}\""
  | .any => "any result"

/-- Whether a summarised result meets the expectation. -/
def Expect.accepts : Expect → Except Error String → Bool
  | .ok, .ok _ => true
  | .okEq s, .ok t => s == t
  | .err, .error _ => true
  | .errMsg sub, .error e => hasSub (errS e) sub
  | .errLimit k, .error (.limitExceeded k') => k == k'
  | .errCycle sub, .error e@(.cycle _ _) => hasSub (errS e) sub
  | .any, _ => true
  | _, _ => false

/-- Merged / repaired entries of `minimal-valid.pdf`: the same offsets both ways. -/
def minimalEntries : String :=
  "0:f0/65535,1:@15/0,2:@64/0,3:@121/0,4:@247/0,5:@334/0"

/-- **The expected-outcomes table**: per file, `(entry point, expectation)`. Entry-point keys
are `loadChain`, `repair`, `scanObjects`, `openFile`, `parse`, `getObject obj N` (through
the opened document), `parseIndirectAt obj N`, `parseObjectAt obj N` and
`parseIndirectResolved obj N`. Missing rows mean `Expect.any`. -/
def expectations : String → List (String × Expect)
  | "minimal-valid.pdf" =>
    [("loadChain", .okEq s!"revs=[404] entries={minimalEntries}"),
     ("repair", .okEq s!"entries={minimalEntries} root=(some (1, 0))"),
     ("openFile", .okEq "strict revs=1 objects=6"), ("parse", .okEq "strict root=(1, 0)"),
     ("scanObjects",
      .okEq "[(1, (0, 15)), (2, (0, 64)), (3, (0, 121)), (4, (0, 247)), (5, (0, 334))]"),
     ("parseIndirectAt obj 1", .ok), ("parseIndirectAt obj 2", .ok),
     ("parseIndirectAt obj 3", .ok), ("parseIndirectAt obj 4", .ok),
     ("parseIndirectAt obj 5", .ok)]
  -- the Bogk & Schöpl hang: two tables whose /Prev point at each other. The strict path
  -- rejects it with a cycle error, which is final (task 2.13, M2): openFile and parse return
  -- it although the repair scan on its own would recover the objects.
  | "xref-prev-cycle.pdf" =>
    [("loadChain", .errCycle "xref /Prev cycle"), ("repair", .ok),
     ("openFile", .errCycle "xref /Prev cycle"), ("parse", .errCycle "xref /Prev cycle")]
  -- a cycle of length 1
  | "xref-prev-self.pdf" =>
    [("loadChain", .errCycle "xref /Prev cycle"), ("repair", .ok),
     ("openFile", .errCycle "xref /Prev cycle"), ("parse", .errCycle "xref /Prev cycle")]
  -- the plain object parser does not resolve indirect /Length (error); the resolving one
  -- detects the self-reference
  | "length-self-ref.pdf" =>
    [("loadChain", .ok), ("repair", .ok),
     ("parseIndirectAt obj 4", .err),
     ("parseIndirectResolved obj 4", .errCycle "cyclic /Length"),
     -- the root is sound, so the file opens strictly; the cycle is final where it is met:
     -- resolving object 4 (the page contents) through the opened document
     ("openFile", .okEq "strict revs=1 objects=6"), ("parse", .okEq "strict root=(1, 0)"),
     ("getObject obj 4", .errCycle "cyclic /Length")]
  -- The file's xref stream is structurally valid, so loadChain succeeds since task 2.4a;
  -- the attack is the /Length cycle 4 → 6 (in object stream 5) → stream 5 → 4, which only
  -- appears when objects are resolved: resolving object 4's /Length is a cycle (task 2.14).
  -- Object 5's own /Length `4 0 R` names a stream, not an integer object: resolving 5 fails
  -- as malformed ("expected endobj") before any cycle is reached (the stream 4 is never
  -- parsed as a stream there), so its rows stay `.err`.
  | "length-mutual.pdf" =>
    [("loadChain", .ok), ("repair", .ok),
     ("parseIndirectAt obj 4", .err), ("parseIndirectAt obj 5", .err),
     ("parseIndirectResolved obj 4", .errCycle "cyclic /Length"),
     ("parseIndirectResolved obj 5", .err),
     -- opens strictly (the root is sound); the cycle is final where it is met: resolving
     -- object 4 (the page contents) through the opened document
     ("openFile", .okEq "strict revs=1 objects=8"), ("parse", .okEq "strict root=(1, 0)"),
     ("getObject obj 4", .errCycle "cyclic /Length"), ("getObject obj 5", .err)]
  -- Structure-level attacks for Phases 4/5 (page tree, XObject nesting): the xref and the
  -- root are sound, so the files open strictly; the cycles are for the page-tree and content
  -- layers to reject.
  | "pages-kids-cycle.pdf" =>
    [("openFile", .okEq "strict revs=1 objects=6"), ("parse", .okEq "strict root=(1, 0)")]
  -- task 5.2b: the self-drawing form is expanded once; its inner `Do` is cut by the visited
  -- set with one warning (not an error); only the /BBox clip item is emitted
  | "xobject-recursive.pdf" =>
    [("openFile", .okEq "strict revs=1 objects=7"), ("parse", .okEq "strict root=(1, 0)"),
     ("interpret", .okEq "pages=1 forms=1 ops=2 items=1 warnings=1 truncated=false")]
  -- Fm1 → Fm2 → Fm1: both expanded once, the second Fm1 cut (one warning)
  | "xobject-mutual.pdf" =>
    [("openFile", .okEq "strict revs=1 objects=8"), ("parse", .okEq "strict root=(1, 0)"),
     ("interpret", .okEq "pages=1 forms=2 ops=7 items=4 warnings=1 truncated=false")]
  -- 16-way fan-out over 8 levels (16^8 expansions without a cap): stopped by the
  -- form-expansion cap `Limits.maxFormsPerPage` = 100000, one warning per form `Do` skipped after it
  | "xobject-fanout.pdf" =>
    [("openFile", .okEq "strict revs=1 objects=14"), ("parse", .okEq "strict root=(1, 0)"),
     ("interpret", .okEq "pages=1 forms=100000 ops=287571 items=193745 warnings=81 truncated=false")]
  -- xref stream whose entry places object 5 in object stream 5 (task 2.4a rejects it; a
  -- cycle error since task 2.13, so openFile and parse do not fall back to repair)
  | "objstm-self-container.pdf" =>
    [("loadChain", .errCycle "own object stream"), ("repair", .ok),
     ("openFile", .errCycle "own object stream"), ("parse", .errCycle "own object stream")]
  -- the 100,000-deep array must hit the depth limit, not the native stack
  | "deep-nesting.pdf" =>
    [("loadChain", .ok), ("repair", .ok),
     ("parseIndirectAt obj 6", .errLimit .objectDepth),
     ("parseObjectAt obj 6", .errLimit .objectDepth),
     ("openFile", .okEq "strict revs=1 objects=7"), ("parse", .okEq "strict root=(1, 0)"),
     ("getObject obj 6", .errLimit .objectDepth)]
  -- repair rule R6 (task 12.7e): object streams found only by the scan (no xref data); repair
  -- must open each within its budgets
  | "objstm-n-overflow.pdf" | "objstm-dup-claim.pdf" | "objstm-nested.pdf" | "objstm-huge-n.pdf" =>
    [("repair", .ok), ("openFile", .ok)]
  | _ => []

/-- The files the table is about; each must exist in the corpus. -/
def knownFiles : List String :=
  ["minimal-valid.pdf", "xref-prev-cycle.pdf", "xref-prev-self.pdf", "length-self-ref.pdf",
   "length-mutual.pdf", "pages-kids-cycle.pdf", "xobject-recursive.pdf", "xobject-mutual.pdf",
   "xobject-fanout.pdf",
   "objstm-self-container.pdf", "deep-nesting.pdf",
   "objstm-n-overflow.pdf", "objstm-dup-claim.pdf", "objstm-nested.pdf", "objstm-huge-n.pdf"]

/-! ## Timed calls -/

/-- Running totals for one file or variant group. -/
structure Acc where
  failures : Nat := 0
  calls : Nat := 0
  maxCallNs : Nat := 0
  totalNs : Nat := 0

/-- Run `f ()` between two clock readings; the result is matched on (hence fully evaluated,
Lean being strict) before the second reading. -/
@[noinline] def timeIt {α : Type} (f : Unit → Except Error α) : IO (Except Error α × Nat) := do
  let t0 ← IO.monoNanosNow
  match f () with
  | .ok v => do
    let t1 ← IO.monoNanosNow
    pure (.ok v, t1 - t0)
  | .error e => do
    let t1 ← IO.monoNanosNow
    pure (.error e, t1 - t0)

/-- Render a summarised result. -/
def showR : Except Error String → String
  | .ok s => s!"ok {s}"
  | .error e => s!"error {errS e}"

/-- Run one entry point, check its expectation and the per-call time bound, update `st`. -/
def call {α : Type} (st : IO.Ref Acc) (ctx entry : String) (exp : Expect) (summ : α → String)
    (f : Unit → Except Error α) : IO (Except Error α) := do
  let (r, ns) ← timeIt f
  let rs : Except Error String := match r with
    | .ok v => .ok (summ v)
    | .error e => .error e
  let mut bad := 0
  if !exp.accepts rs then
    IO.println s!"  FAIL {ctx} / {entry}: expected {exp.describe}, got {showR rs}"
    bad := bad + 1
  let callBound := callBoundNs * (← timeScale)
  if ns > callBound then
    IO.println s!"  FAIL {ctx} / {entry}: took {fmtMs ns} (bound {fmtMs callBound})"
    bad := bad + 1
  if (← IO.getEnv "SAFEPDF_ADV_VERBOSE").isSome then
    IO.println s!"    {ctx} / {entry}: {showR rs} [{fmtMs ns}]"
  st.modify fun a =>
    { a with
      failures := a.failures + bad
      calls := a.calls + 1
      maxCallNs := max a.maxCallNs ns
      totalNs := a.totalNs + ns }
  return r

/-! ## Byte helpers -/

/-- Every offset at which `pat` occurs. -/
def findAll (b : ByteArray) (pat : String) : List Nat :=
  let p := pat.toUTF8.toList
  (List.range b.size).filter (Parse.matchesAt b p)

/-- The position just after the `obj` keyword of the header at `off` (searched in the next
40 bytes). -/
def bodyPos (b : ByteArray) (off : Nat) : Option Nat :=
  ((List.range 40).find? fun i => Parse.matchesAt b "obj".toUTF8.toList (off + i)).map
    (off + · + 3)

/-- The decimal number of at most `w` digits at `p`. -/
def readNum (b : ByteArray) (p w : Nat) : Nat := (Parse.readDigits b w p 0).1

/-- The number of decimal digits at `p` (at most 20). -/
def digitCount (b : ByteArray) (p : Nat) : Nat := (Parse.readDigits b 20 p 0).2 - p

/-- Overwrite the `w` bytes at `p` with `v`, zero-padded; `none` if `v` needs more digits. -/
def setNum (b : ByteArray) (p w v : Nat) : Option ByteArray :=
  let s := toString v
  if s.length > w then none
  else some (b.extract 0 p ++ ("".pushn '0' (w - s.length) ++ s).toUTF8 ++ b.extract (p + w) b.size)

/-- Offsets of `xref` keywords at the start of a line (excludes `startxref`). -/
def xrefOffsets (b : ByteArray) : List Nat :=
  (findAll b "xref").filter fun i => i == 0 || b[i - 1]? == some 10 || b[i - 1]? == some 13

/-- Start offsets of the `/Prev` values. -/
def prevPositions (b : ByteArray) : List Nat := (findAll b "/Prev ").map (· + 6)

/-- Start offset of the `startxref` value (after `startxref` and one EOL byte). -/
def startxrefPos (b : ByteArray) : Option Nat := (findAll b "startxref").getLast?.map (· + 10)

/-! ## Per-file runs -/

/-- The content runner's document access (as the `svg` view's `docSource`). -/
def docSrc (lim : Limits) (doc : Core.Doc.Doc) : Core.Content.Source Core.Filter.Budget :=
  ⟨fun b n g => (doc.file.getObject lim n g, b),
   fun b n st =>
     let r := Core.Doc.decodeBodyB doc.file lim b (Core.Doc.offsetOf doc.file n) (.stream st)
     (Core.Doc.contentData (Core.Doc.offsetOf doc.file n) r.1, r.2)⟩

/-- Run every page's content of `doc` with its resources (one document budget); summary of
the totals. Pages whose contents do not decode count as such. -/
def interpretDoc (lim : Limits) (doc : Core.Doc.Doc) : String :=
  let env : Core.Content.Env Core.Filter.Budget Unit :=
    { cfg := { limits := lim }, src := docSrc lim doc, observe := fun u _ _ _ => u }
  let r := doc.pages.foldl (fun (acc : Core.Filter.Budget × Nat × Nat × Nat × Nat × Bool × Nat)
      page =>
    let (b, forms, ops, items, warns, tr, bad) := acc
    match doc.decodeContentsB lim b page with
    | (.error _, b) => (b, forms, ops, items, warns, tr, bad + 1)
    | (.ok parts, b) =>
      let bytes := parts.foldl (fun a p => (a.push 32) ++ p) ByteArray.empty
      let st := Core.Content.runBytes env (page.resources.getD []) bytes b ()
      (st.s, forms + st.forms, ops + st.ops, items + st.items.size, warns + st.warnings,
        tr || st.truncated, bad)) (Core.Filter.Budget.init lim, 0, 0, 0, 0, false, 0)
  let (_, forms, ops, items, warns, tr, bad) := r
  let badS := if bad == 0 then "" else s!" undecodable={bad}"
  s!"pages={doc.pages.size} forms={forms} ops={ops} items={items} warnings={warns} truncated={tr}{badS}"

/-- `interpretDoc` over the opened document `d`. -/
def interpretAll (lim : Limits) (d : Core.Open.OpenDoc) : Except Error String := do
  let doc ← Core.Doc.ofOpen lim d
  return interpretDoc lim doc

/-- A `lookup` for `parseIndirectResolved` and the fuel (object count) from a section. -/
def lookupOf (sec : XrefSection) : (Nat → Option XrefEntry) × Nat :=
  (fun k => Chain.lookupEntry k sec.entries, sec.entries.length)

/-- Run every entry point on one corpus file. Returns the number of failures. -/
def runFile (name : String) (bytes : ByteArray) : IO Nat := do
  let st ← IO.mkRef ({} : Acc)
  let rows := expectations name
  let used ← IO.mkRef ([] : List String)
  let ex := fun (k : String) => do
    used.modify (k :: ·)
    return (rows.lookup k).getD Expect.any
  let lim := Limits.default
  let chain ← call st name "loadChain" (← ex "loadChain") chainS
    (fun _ => Chain.loadChain lim bytes)
  let rep ← call st name "repair" (← ex "repair") repairS (fun _ => Repair.repair lim bytes)
  let opened ← call st name "openFile" (← ex "openFile") openS
    (fun _ => Core.Open.openFile lim bytes)
  let _ ← call st name "parse" (← ex "parse") docS (fun _ => SafePdf.parse bytes)
  let objs ← call st name "scanObjects" (← ex "scanObjects") (fun l => s!"{l}")
    (fun _ => .ok (Repair.scanObjects lim bytes))
  let objs := match objs with
    | .ok l => l
    | .error _ => []
  -- object resolution through the opened document (cycles below the root surface here)
  match opened with
  | .ok d =>
    let _ ← call st name "interpret" (← ex "interpret") id (fun _ => interpretAll lim d)
    for (n, g, _) in objs do
      let k := s!"getObject obj {n}"
      let _ ← call st name k (← ex k) (fun _ => "body") (fun _ => d.getObject lim n g)
  | .error _ => pure ()
  for (n, _, off) in objs do
    let k := s!"parseIndirectAt obj {n}"
    let _ ← call st name k (← ex k) indS (fun _ => parseIndirectAt lim bytes off)
    match bodyPos bytes off with
    | some p =>
      let k := s!"parseObjectAt obj {n}"
      let _ ← call st name k (← ex k) (fun r => s!"end {r.2}") (fun _ => parseObjectAt lim bytes p)
    | none => pure ()
  if name.startsWith "length-" then
    let sec? : Option XrefSection := match chain, rep with
      | .ok revs, _ => some (Chain.mergeChain revs)
      | .error _, .ok (s, _) => some s
      | .error _, .error _ => none
    match sec? with
    | none =>
      IO.println s!"  FAIL {name}: no xref data (loadChain and repair both failed) for /Length"
      st.modify fun a => { a with failures := a.failures + 1 }
    | some sec =>
      let (lookup, fuel) := lookupOf sec
      for (n, _, off) in objs do
        let k := s!"parseIndirectResolved obj {n}"
        let _ ← call st name k (← ex k) indS
          (fun _ => Length.parseIndirectResolved lookup lim bytes fuel off)
  let usedKeys ← used.get
  for (k, _) in rows do
    if !usedKeys.contains k then
      IO.println s!"  FAIL {name} / {k}: expectation row never exercised"
      st.modify fun a => { a with failures := a.failures + 1 }
  let a ← st.get
  let mut f := a.failures
  let fileBound := fileBoundNs * (← timeScale)
  if a.totalNs > fileBound then
    IO.println s!"  FAIL {name}: total {fmtMs a.totalNs} (bound {fmtMs fileBound})"
    f := f + 1
  IO.println s!"  {name}: {a.calls} calls, {rows.length} expectation rows, total {fmtMs a.totalNs}, max call {fmtMs a.maxCallNs}, {f} failures"
  return f

/-! ## Long-structure files (task 13.5) -/

/-- An API error as a core error, for the expectation table: `Api.Error.pdf` unwraps, the
others (page out of range, bad zoom, repair refused) become `unsupported` with their message. -/
def apiErr : Api.Error → Error
  | .pdf e => e
  | e => .unsupported e.message

/-- One stage of a long-structure file: the expected outcome and the time budget in
milliseconds (multiplied by `SAFEPDF_TIME_SCALE`). -/
structure StageRow where
  /-- `open`, `interpret`, `text`, `render`, `partial`, `links` or `outline`. -/
  stage : String
  /-- Expected outcome (a summary as `runStage` prints it, or an error). -/
  expect : Expect
  /-- Time budget, ms. -/
  budgetMs : Nat

/-- Every page of `d` through `f`, folded with `step`; the first error stops the fold. -/
def overPages {α β : Type} (d : Api.Document) (init : β) (f : Nat → Except Api.Error α)
    (step : β → α → β) : Except Error β := Id.run do
  let mut acc := init
  for i in [0:d.pageCount] do
    match f i with
    | .ok a => acc := step acc a
    | .error e => return .error (apiErr e)
  return .ok acc

/-- The work of one stage on an opened document, as a summary:
* `interpret`: `interpretDoc` (every page's content through `Core.Content.runBytes`);
* `text`: `Api.pageText` of every page (total glyphs);
* `render`: `Api.renderPage` of every page at zoom 1 (72 dpi);
* `partial`: `Api.renderPagePartial` of every page at zoom 1 (pages rendered completely);
* `links`: `Api.pageLinks` of every page (links, and links whose target is a page);
* `outline`: `Api.outline` (items). -/
def runStage (d : Api.Document) : String → Except Error String
  | "interpret" => .ok (interpretDoc d.limits d.doc)
  | "text" => (overPages d 0 (fun i => Api.pageText d i) fun g t => g + t.glyphs.size).map
      fun g => s!"pages={d.pageCount} glyphs={g}"
  | "render" => (overPages d 0 (fun i => Api.renderPage d i 1) fun n _ => n + 1).map
      fun n => s!"pages={n}"
  | "partial" => (overPages d (0, 0) (fun i => Api.renderPagePartial d i 1)
      fun (n, c) r => (n + 1, if r.complete then c + 1 else c)).map
      fun (n, c) => s!"pages={n} complete={c}"
  | "links" => (overPages d (0, 0) (fun i => Api.pageLinks d i) fun (n, k) ls =>
      (n + ls.length, k + (ls.filter fun l => match l.target with
        | .page _ _ => true
        | _ => false).length)).map
      fun (n, k) => s!"links={n} toPage={k}"
  | "outline" => .ok s!"items={(Api.outline d).length}"
  | s => .error (.unsupported s!"unknown stage {s}")

/-- Summary of an opened API document. -/
def apiDocS (d : Api.Document) : String :=
  s!"pages={d.pageCount} repaired={d.repaired}"

/-- Short rendering of a stage result for the per-file line. -/
def shortR : Except Error String → String
  | .ok _ => "ok"
  | .error e => errS e

/-- **The long-structure table** (task 13.5): per file, one row per stage. Every file has
`open`, `interpret`, `text` and `render` rows; `partial`, `links` and `outline` where the file
is about them. Budgets are set from local measurements (see the module doc). -/
def longFiles : List (String × List StageRow) := [
    ("long-path.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=1000003 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .errLimit .renderWork, 2000⟩]),
    ("long-stroke.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=1000003 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .errLimit .renderWork, 3000⟩]),
    ("long-stroke-shading.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=1000004 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .errLimit .renderWork, 3000⟩,
       ⟨"partial", .okEq "pages=1 complete=0", 3000⟩]),
    ("long-stroke-tiling.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=1000004 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .errLimit .renderWork, 3000⟩,
       ⟨"partial", .okEq "pages=1 complete=0", 3000⟩]),
    ("long-stroke-dashed.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=1000004 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .errLimit .renderWork, 6000⟩,
       ⟨"partial", .okEq "pages=1 complete=0", 6000⟩]),
    ("long-stroke-dashed-solid.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=1000004 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .errLimit .renderWork, 4000⟩,
       ⟨"partial", .okEq "pages=1 complete=0", 4000⟩]),
    ("long-stroked-text.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=9 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=32000", 2000⟩,
       ⟨"render", .errLimit .renderWork, 2000⟩,
       ⟨"partial", .okEq "pages=1 complete=0", 2000⟩]),
    ("wide-dict.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=5 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=5", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("wide-inline-dict.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=9 items=2 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=5", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("clip-stack.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=14005 items=2001 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .errLimit .renderWork, 3000⟩,
       ⟨"partial", .okEq "pages=1 complete=0", 3000⟩]),
    ("full-fills.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=30000 items=10000 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .errLimit .renderWork, 2000⟩,
       ⟨"partial", .okEq "pages=1 complete=0", 2000⟩]),
    ("page-tree-kids.pdf",
      [⟨"open", .okEq "pages=30000 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=30000 forms=0 ops=0 items=0 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=30000 glyphs=0", 2000⟩,
       ⟨"render", .okEq "pages=30000", 2000⟩]),
    ("many-revisions.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=5 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=5", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("lookups-font.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=60003 items=30000 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=30000", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("lookups-font-indirect.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=60003 items=30000 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=30000", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("lookups-xobject.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=30000 ops=90000 items=60000 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("lookups-extgstate.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=90000 items=30000 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("lookups-colorspace.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=120000 items=30000 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("distinct-fonts.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=60003 items=30000 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=30000", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("dests-names.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=5 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=5", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩,
       ⟨"links", .okEq "links=4096 toPage=4096", 2000⟩]),
    ("dests-name-tree.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=5 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=5", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩,
       ⟨"links", .okEq "links=4096 toPage=4096", 2000⟩]),
    ("objstm-annots.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=5 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=5", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩,
       ⟨"links", .okEq "links=4096 toPage=4096", 2000⟩]),
    ("objstm-pages.pdf",
      [⟨"open", .okEq "pages=7500 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=7500 forms=0 ops=0 items=0 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=7500 glyphs=0", 2000⟩,
       ⟨"render", .okEq "pages=7500", 2000⟩]),
    ("objstm-cache.pdf",
      [⟨"open", .okEq "pages=64 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=64 forms=0 ops=320 items=64 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=64 glyphs=128", 4000⟩,
       ⟨"render", .okEq "pages=64", 3000⟩]),
    ("objstm-redecode.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=5 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=5", 3000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩,
       ⟨"links", .okEq "links=4096 toPage=4096", 2000⟩]),
    ("objstm-overshare.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=320 items=64 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=182", 6000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩,
       ⟨"links", .okEq "links=0 toPage=0", 2000⟩]),
    ("flat-outline.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=5 items=1 warnings=0 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=5", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩,
       ⟨"outline", .okEq "items=30000", 2000⟩]),
    ("unclosed-brackets.pdf",
      [⟨"open", .okEq "pages=2 repaired=false", 2000⟩,
       ⟨"interpret", .ok, 2000⟩,
       ⟨"text", .okEq "pages=2 glyphs=10", 2000⟩,
       ⟨"render", .okEq "pages=2", 2000⟩]),
    ("long-number-box.pdf",
      [⟨"open", .errMsg "badNumber", 2000⟩]),
    ("long-number-content.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=6 items=0 warnings=3 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩]),
    ("long-number-huge.pdf",
      [⟨"open", .okEq "pages=1 repaired=false", 2000⟩,
       ⟨"interpret", .okEq "pages=1 forms=0 ops=6 items=0 warnings=3 truncated=false", 2000⟩,
       ⟨"text", .okEq "pages=1 glyphs=0", 2000⟩,
       ⟨"render", .okEq "pages=1", 2000⟩])]

/-- The stages of a file run in this order (`open` first: the others need the document). -/
def stageOrder : List String :=
  ["interpret", "text", "render", "partial", "links", "outline"]

/-- Number of timed runs per stage (`SAFEPDF_ADV_LONG_REPEAT`, default 1); the minimum is
reported and checked. -/
def longRepeat : IO Nat := do
  match (← IO.getEnv "SAFEPDF_ADV_LONG_REPEAT") with
  | some s => return max 1 (s.toNat?.getD 1)
  | none => return 1

/-- `f` timed `k` times (`k ≥ 1`): the last result and the minimum time. -/
def timeMin {α : Type} (k : Nat) (f : Unit → Except Error α) : IO (Except Error α × Nat) := do
  let (r0, t0) ← timeIt f
  let mut r := r0
  let mut best := t0
  for _ in [1:k] do
    let (r', t) ← timeIt f
    r := r'
    best := min best t
  return (r, best)

/-- Check one stage result against its row; returns the failures (0 to 2) and the part of the
per-file line. -/
def checkStage (name : String) (row : StageRow) (r : Except Error String) (ns : Nat) :
    IO (Nat × String) := do
  let mut bad := 0
  if !row.expect.accepts r then
    IO.println s!"  FAIL {name} / {row.stage}: expected {row.expect.describe}, got {showR r}"
    bad := bad + 1
  let budget := row.budgetMs * 1000000 * (← timeScale)
  if ns > budget then
    IO.println s!"  FAIL {name} / {row.stage}: took {fmtMs ns} (budget {fmtMs budget})"
    bad := bad + 1
  if (← IO.getEnv "SAFEPDF_ADV_VERBOSE").isSome then
    IO.println s!"    {name} / {row.stage}: {showR r} [{fmtMs ns}]"
  return (bad, s!"{row.stage} {shortR r} {fmtMs ns}/{budget / 1000000} ms")

/-- Run the stages of one long-structure file. Returns the number of failures. -/
def runLong (name : String) (rows : List StageRow) (bytes : ByteArray) : IO Nat := do
  let k ← longRepeat
  let mut f := 0
  let mut parts : List String := []
  let used ← IO.mkRef ([] : List String)
  let openRow := (rows.find? (·.stage == "open")).getD ⟨"open", .ok, 0⟩
  used.modify ("open" :: ·)
  let (od, ns) ← timeMin k fun _ => (Api.openBytes bytes).mapError apiErr
  let (b, p) ← checkStage name openRow (od.map apiDocS) ns
  f := f + b
  parts := parts ++ [p]
  match od with
  | .error _ => pure ()
  | .ok d =>
    for st in stageOrder do
      match rows.find? (·.stage == st) with
      | none => pure ()
      | some row =>
        used.modify (st :: ·)
        let (r, ns) ← timeMin k fun _ => runStage d st
        let (b, p) ← checkStage name row r ns
        f := f + b
        parts := parts ++ [p]
  let u ← used.get
  for row in rows do
    if !u.contains row.stage then
      IO.println s!"  FAIL {name} / {row.stage}: stage not run (the file did not open)"
      f := f + 1
  IO.println s!"  {name}: {", ".intercalate parts}{if k > 1 then s!" (min of {k})" else ""}; {f} failures"
  (← IO.getStdout).flush
  return f

/-- **The container cache stays under its cap** (task 13.43) on `objstm-cache.pdf`, opened
with the default limits: 64 containers, so each gets a share of 1 MiB of the 64 MiB
`Limits.maxCachedObjStmBytes`; the 32 of 1,000,000 decoded bytes are kept, the 32 of 3 MiB are
not, and the cache then holds (every container forced through the debug accessors) more than
32,000,000 bytes but at most the cap, while the same table without the cap
(`maxCachedObjStmBytes` = 2⁴⁰) would hold more than the cap. Every font object (the members, 68 to 131) fetched
through the cache is a dictionary. Returns the number of failures. -/
def runCacheCap (bytes : ByteArray) : IO Nat := do
  match Api.openBytes bytes with
  | .error e =>
    IO.println s!"  FAIL objstm-cache.pdf / cache: does not open ({errS (apiErr e)})"
    return 1
  | .ok d =>
    let objs := d.doc.objs
    let cap := objs.limits.maxCachedObjStmBytes
    let t0 ← IO.monoNanosNow
    let counts := objs.slotCounts
    let held := objs.heldBytes
    let unc := (SafePdf.Core.Doc.ObjStmIdx.of { objs.limits with maxCachedObjStmBytes := 1 <<< 40 }
      d.doc.file).heldBytes
    let fonts := (List.range 64).all fun i =>
      match d.doc.getObjectC objs.limits (68 + i) 0 with
      | .ok (.obj (.dict _)) => true
      | _ => false
    let t1 ← IO.monoNanosNow
    let mut bad := 0
    if counts != (32, 32, 0) then
      IO.println s!"  FAIL objstm-cache.pdf / cache: kept, over, failed = {counts}, expected (32, 32, 0)"
      bad := bad + 1
    if !(held ≤ cap && 32000000 < held) then
      IO.println s!"  FAIL objstm-cache.pdf / cache: holds {held} bytes, expected (32000000, {cap}]"
      bad := bad + 1
    if !(cap < unc) then
      IO.println s!"  FAIL objstm-cache.pdf / cache: uncapped table holds {unc} ≤ cap {cap}"
      bad := bad + 1
    if !fonts then
      IO.println s!"  FAIL objstm-cache.pdf / cache: a font fetch through the cache failed"
      bad := bad + 1
    IO.println s!"  objstm-cache.pdf / cache: kept, over, failed = {counts}, holds {held} of {cap} bytes (uncapped {unc}), {fmtMs (t1 - t0)}; {bad} failures"
    return bad

/-- **A call decodes an over-share container once** (task 13.53) on `objstm-redecode.pdf`,
opened with the default limits: two containers of 40 MiB decoded, each over its 32 MiB share of
`Limits.maxCachedObjStmBytes`, so the document's cache keeps neither (forced through the debug
accessor), while a call window (`Core.Doc.Doc.withWindow`; each container's share of
`maxDecodedTotalBytes` is 512 MiB) keeps both, at most `maxDecodedTotalBytes` in all. The first 4,096
annotation members (objects 6 to 4101, alternating between the two containers) fetched through
one windowed document are link dictionaries, the first and the last equal to their fetch
through the document, within `callBoundNs`. Returns the number of failures. -/
def runWindow (bytes : ByteArray) : IO Nat := do
  match Api.openBytes bytes with
  | .error e =>
    IO.println s!"  FAIL objstm-redecode.pdf / window: does not open ({errS (apiErr e)})"
    return 1
  | .ok d =>
    let objs := d.doc.objs
    let lim := objs.limits
    let counts := objs.slotCounts
    let t0 ← IO.monoNanosNow
    let w := d.doc.withWindow
    let links := (List.range 4096).all fun i =>
      match w.getObjectC lim (6 + i) 0 with
      | .ok (.obj (.dict _)) => true
      | _ => false
    let t1 ← IO.monoNanosNow
    let held := Core.Doc.objStmHeld
      (Core.Doc.ObjStmWin.over d.doc.file lim objs.tbl).tbl.get
    let same := [6, 4101].all fun n =>
      match w.getObjectC lim n 0, d.doc.getObjectC lim n 0 with
      | .ok (.obj a), .ok (.obj b) => a == b
      | _, _ => false
    let bound := callBoundNs * (← timeScale)
    let mut bad := 0
    if counts != (0, 2, 0) then
      IO.println s!"  FAIL objstm-redecode.pdf / window: kept, over, failed = {counts}, expected (0, 2, 0)"
      bad := bad + 1
    if !links then
      IO.println s!"  FAIL objstm-redecode.pdf / window: an annotation fetch through the window failed"
      bad := bad + 1
    if !(80000000 < held && held ≤ lim.maxDecodedTotalBytes) then
      IO.println s!"  FAIL objstm-redecode.pdf / window: holds {held} bytes, expected (80000000, {lim.maxDecodedTotalBytes}]"
      bad := bad + 1
    if !same then
      IO.println s!"  FAIL objstm-redecode.pdf / window: a fetch through the window differs"
      bad := bad + 1
    if t1 - t0 > bound then
      IO.println s!"  FAIL objstm-redecode.pdf / window: 4,096 fetches took {fmtMs (t1 - t0)} (bound {fmtMs bound})"
      bad := bad + 1
    IO.println s!"  objstm-redecode.pdf / window: document cache kept, over, failed = {counts}; 4,096 fetches through one window {fmtMs (t1 - t0)}, window holds {held} of {lim.maxDecodedTotalBytes} bytes; {bad} failures"
    return bad

/-- **No call decodes an object stream more than once** (task 13.57) on
`objstm-overshare.pdf`, opened with the default limits: eight containers of 130 MiB decoded,
together more than `Limits.maxDecodedTotalBytes`, so each is over its 128 MiB share of a call
window. The viewer fetch (`Doc.getObjectV`) decodes a container under its share
(`Doc.shareLimits`, 96 MiB here), so all eight end in `limitExceeded` (the document's viewer
slots, forced through the debug accessor, hold 8 failures) and every member fetched through it
is a `limitExceeded` error, while the plain fetch (`Doc.getObjectC`, the strict parser's view,
used by the writer) still reads them (one font, one annotation). On a freshly opened document,
4,097 annotation fetches through one window, then `Api.pageAnnotations` (4,096 entries),
`Api.pageLinks`, `Api.pageText` and `Api.renderPage` of the page together decode each
container once (before 13.57 each fetch decoded 130 MiB: about 0.5 s each), within three
times `callBoundNs` (the budget rule of the long-structure table: four times the 1.5 s
measured, rounded). Returns the number of failures. -/
def runOvershare (bytes : ByteArray) : IO Nat := do
  match Api.openBytes bytes, Api.openBytes bytes with
  | .error e, _ | _, .error e =>
    IO.println s!"  FAIL objstm-overshare.pdf / overshare: does not open ({errS (apiErr e)})"
    return 1
  | .ok d, .ok d0 =>
    let lim := d.doc.objs.limits
    let t0 ← IO.monoNanosNow
    let w := d.doc.withWindow
    let refused := (List.range 4097).all fun i =>
      match w.getObjectV lim (13 + i % 8) 0 with
      | .error (.limitExceeded _) => true
      | _ => false
    let t1 ← IO.monoNanosNow
    let annots := match Api.pageAnnotations d 0 with
      | .ok as => as.length
      | .error _ => 9999
    let links := match Api.pageLinks d 0 with
      | .ok ls => ls.length
      | .error _ => 9999
    let text := match Api.pageText d 0 with
      | .ok t => t.glyphs.size
      | .error _ => 9999
    let render := match Api.renderPage d 0 1 with
      | .ok img => img.w
      | .error _ => 0
    let t2 ← IO.monoNanosNow
    let countsS := d.doc.objs.slotCountsS
    let plain := [5, 13].all fun n =>
      match d0.doc.getObjectC lim n 0 with
      | .ok (.obj (.dict _)) => true
      | _ => false
    let bound := 3 * callBoundNs * (← timeScale)
    let mut bad := 0
    if !refused then
      IO.println s!"  FAIL objstm-overshare.pdf / overshare: a member fetched through the window is not limitExceeded"
      bad := bad + 1
    if annots != 0 || links != 0 || text == 9999 || render == 0 then
      IO.println s!"  FAIL objstm-overshare.pdf / overshare: annotations {annots}, links {links}, text glyphs {text}, render width {render}; expected 0, 0, a text, an image"
      bad := bad + 1
    if countsS != (0, 0, 8) then
      IO.println s!"  FAIL objstm-overshare.pdf / overshare: viewer slots kept, over, failed = {countsS}, expected (0, 0, 8)"
      bad := bad + 1
    if !plain then
      IO.println s!"  FAIL objstm-overshare.pdf / overshare: the plain fetch of a member failed"
      bad := bad + 1
    if t2 - t0 > bound then
      IO.println s!"  FAIL objstm-overshare.pdf / overshare: took {fmtMs (t2 - t0)} (bound {fmtMs bound})"
      bad := bad + 1
    IO.println s!"  objstm-overshare.pdf / overshare: 4,097 fetches through one window {fmtMs (t1 - t0)} (all limitExceeded), then annotations, links, text, render {fmtMs (t2 - t1)}; viewer slots kept, over, failed = {countsS}; {bad} failures"
    return bad

/-! ## Signature attacks (task 14.13) -/

open SafePdf.Core.Sig.Coverage (ChangeKind)
open SafePdf.Core.Sig.X509 (ChainStatus)
open SafePdf.Api (SigVerdict)

/-- The trust anchor of the signature files (written by `generate.py`). -/
def sigAnchorFile : String := "sig-root.der"

/-- The time of the signature cases: 2026-12-05 12:00:00Z (as `Tests/Signatures.lean`). -/
def sigNow : Core.Sig.X509.Time := Core.Sig.X509.Time.ofUnix 1796472000

/-- What `Api.verifySignatures` must return for a signature file. -/
inductive SigExpect where
  /-- One verdict with this summary text. -/
  | verdict (summary : String)
  /-- No verdict: the call fails (the file does not open on the strict path) with an error
  whose text contains `sub`. -/
  | error (sub : String)

/-- One signature file: the attack class, the expectation, further checks on the verdict, the
recorded finding when the verdict is not the honest one, and the time budget (ms, multiplied by
`SAFEPDF_TIME_SCALE`). -/
structure SigRow where
  /-- File name in `Tests/adversarial`. -/
  file : String
  /-- Attack class (control, USF, ISA, SWA, shadow, tamper, ByteRange, certificate, OID,
  attributes). -/
  attack : String
  /-- The expected outcome. -/
  expect : SigExpect
  /-- Checks on the single verdict: (name, check). -/
  checks : List (String × (SigVerdict → Bool)) := []
  /-- A finding: the verdict the file should get (the row then records the current verdict,
  and checks that it is *not* flagged, so a fix shows up as a failure to update the row). -/
  gap : Option String := none
  /-- Time budget for the whole `verifySignatures` call, ms. -/
  budgetMs : Nat := 300

/-- The coverage of a verdict as `(covered, sections, changes)`. -/
def sigCov (v : SigVerdict) : Option (Nat × Nat × List (Nat × ChangeKind)) :=
  match v.coverage with
  | .ok k n ch => some (k, n, ch)
  | _ => none

/-- Check: the coverage is exactly `(k, n, ch)`. -/
def covIs (k n : Nat) (ch : List (Nat × ChangeKind)) : String × (SigVerdict → Bool) :=
  (s!"coverage {k} of {n}, changes {ch.map (·.1)}", fun v => sigCov v == some (k, n, ch))

/-- Check: the trailer changes, as text (task 14.19). -/
def trailerIs (ts : List String) : String × (SigVerdict → Bool) :=
  (s!"trailer changes {ts}", fun v => v.trailerChanges.map (·.text) == ts)

/-- Check: the bytes after the covered prefix (task 14.20). -/
def trailingIs (n : Nat) : String × (SigVerdict → Bool) :=
  (s!"{n} bytes after the covered end", fun v => v.trailing == n)

/-- Check: the cryptography never ran (a structural refusal before it). -/
def noCrypto : String × (SigVerdict → Bool) :=
  ("container not checked", fun v => v.cms == .notChecked && v.chain.isNone)

/-- Check: digest and signature verify (the failure is elsewhere). -/
def cryptoOk : String × (SigVerdict → Bool) :=
  ("digest and signature ok", fun v => v.digest == .ok && v.signature == .ok &&
    v.keyMatch == .same)

/-- Check: chain status. -/
def chainIs (s : ChainStatus) : String × (SigVerdict → Bool) :=
  (s!"chain {repr s}", fun v => (v.chain.map (·.status)) == some s)

/-- Check: the chain is trusted (the failure is not about trust). -/
def trusted : String × (SigVerdict → Bool) := chainIs .trusted

/-- **Flagged** (M14 part 2): invalid, unsupported, signer not trusted, or valid with at least
one object changed after signing, a trailer change (task 14.19) or bytes after the signed
revision that are not displayed (task 14.20) — anything but "covers the whole document" and
"later revisions change no objects". -/
def sigFlagged (v : SigVerdict) : Bool :=
  match v.summary with
  | .validWhole | .validChanged 0 => false
  | _ => true

/-- The ByteRange-flaw verdict text. -/
def brFlaw (tag : String) : SigExpect := .verdict s!"invalid: ByteRange: {tag}"

/-- The signature files and their expected verdicts (README "Signature attacks"). -/
def sigFiles : List SigRow := [
  -- controls (the generator's signatures verify)
  { file := "sig-control.pdf", attack := "control",
    expect := .verdict "valid, covers the whole document",
    checks := [covIs 1 1 [], cryptoOk, trusted, trailingIs 0, trailerIs [],
      ("page 0", fun v => v.page == some 0),
      ("field Sig1", fun v => v.fieldText == some "Sig1")] },
  { file := "sig-control-cades.pdf", attack := "control",
    expect := .verdict "valid, covers the whole document",
    checks := [covIs 1 1 [], cryptoOk, trusted, trailingIs 0, trailerIs [],
      ("ess ok", fun v => v.ess == .ok),
      ("subfilter", fun v => v.subFilter == some "ETSI.CAdES.detached")] },
  -- USF: /Contents or /ByteRange missing, empty, null, of the wrong type
  { file := "sig-usf-contents-missing.pdf", attack := "USF",
    expect := brFlaw "contents-unlocatable", checks := [noCrypto] },
  { file := "sig-usf-contents-null.pdf", attack := "USF",
    expect := brFlaw "contents-unlocatable", checks := [noCrypto] },
  { file := "sig-usf-contents-empty.pdf", attack := "USF",
    expect := .verdict "invalid: the signature is not DER (SafePdf.Core.Der.DerError.truncated 0)",
    checks := [covIs 1 1 []] },
  { file := "sig-usf-contents-string.pdf", attack := "USF",
    expect := brFlaw "contents-unlocatable", checks := [noCrypto] },
  { file := "sig-usf-contents-indirect.pdf", attack := "USF",
    expect := brFlaw "contents-unlocatable", checks := [noCrypto] },
  { file := "sig-usf-byterange-missing.pdf", attack := "USF",
    expect := brFlaw "byterange-missing", checks := [noCrypto] },
  { file := "sig-usf-byterange-empty.pdf", attack := "USF",
    expect := brFlaw "byterange-shape", checks := [noCrypto] },
  -- a null dictionary value is the same as an absent key (ISO 32000-2 §7.3.7)
  { file := "sig-usf-byterange-null.pdf", attack := "USF",
    expect := brFlaw "byterange-missing", checks := [noCrypto] },
  { file := "sig-usf-byterange-string.pdf", attack := "USF",
    expect := brFlaw "byterange-shape", checks := [noCrypto] },
  { file := "sig-usf-byterange-reals.pdf", attack := "USF",
    expect := brFlaw "byterange-shape", checks := [noCrypto] },
  { file := "sig-usf-v-direct.pdf", attack := "USF",
    expect := brFlaw "not-indirect", checks := [noCrypto] },
  -- ISA: a later revision replaces content
  { file := "sig-isa-new-page.pdf", attack := "ISA",
    expect := .verdict "valid, 3 objects changed after signing",
    checks := [covIs 1 2 [(2, .changed), (11, .added), (12, .added)], cryptoOk, trusted] },
  { file := "sig-isa-no-xref.pdf", attack := "ISA",
    expect := .error "data after %%EOF" },
  -- 14.20: 215 bytes after the covered end hold an update (object 8, an xref section, a
  -- trailer) that the strict reader skips because the last startxref points at the signed
  -- revision; a reader that scans for objects shows it
  { file := "sig-isa-stale-startxref.pdf", attack := "ISA",
    expect := .verdict "valid, but 215 bytes after the signed revision are not displayed",
    checks := [covIs 1 1 [], cryptoOk, trusted, trailingIs 215, trailerIs []] },
  { file := "sig-isa-detached-xref.pdf", attack := "ISA",
    expect := .verdict "invalid: the signed bytes are not a complete revision (chain-mismatch)",
    checks := [cryptoOk] },
  -- SWA: the signed bytes still verify, the displayed document differs
  { file := "sig-swa-hole-object.pdf", attack := "SWA",
    expect := brFlaw "gap-not-contents", checks := [noCrypto] },
  { file := "sig-swa-sigdict-moved.pdf", attack := "SWA",
    expect := brFlaw "gap-not-contents", checks := [noCrypto] },
  -- shadow attacks: the change list names the revealing objects
  { file := "sig-shadow-hide.pdf", attack := "shadow",
    expect := .verdict "valid, 1 object changed after signing",
    checks := [covIs 1 2 [(3, .changed)], cryptoOk, trusted] },
  { file := "sig-shadow-hide-free.pdf", attack := "shadow",
    expect := .verdict "valid, 1 object changed after signing",
    checks := [covIs 1 2 [(6, .freed)], cryptoOk, trusted] },
  { file := "sig-shadow-replace.pdf", attack := "shadow",
    expect := .verdict "valid, 1 object changed after signing",
    checks := [covIs 1 2 [(9, .changed)], cryptoOk, trusted] },
  { file := "sig-shadow-hide-replace.pdf", attack := "shadow",
    expect := .verdict "valid, 1 object changed after signing",
    checks := [covIs 1 2 [(3, .changed)], cryptoOk, trusted] },
  -- 14.19: the update only changes the trailer's /Root (1 -> 11, a second document already in
  -- the signed revision), so every object keeps its value; the trailer change reveals it
  { file := "sig-shadow-root-swap.pdf", attack := "shadow",
    expect := .verdict "valid, trailer /Root changed after signing",
    checks := [covIs 1 2 [], cryptoOk, trusted, trailingIs 110,
      trailerIs ["trailer /Root: 1 0 R → 11 0 R"]] },
  -- incremental tampering after signing
  { file := "sig-tamper-annot.pdf", attack := "tamper",
    expect := .verdict "valid, 2 objects changed after signing",
    checks := [covIs 1 2 [(3, .changed), (11, .added)], cryptoOk, trusted] },
  { file := "sig-tamper-field.pdf", attack := "tamper",
    expect := .verdict "valid, 1 object changed after signing",
    checks := [covIs 1 2 [(10, .changed)], cryptoOk, trusted] },
  { file := "sig-tamper-content.pdf", attack := "tamper",
    expect := .verdict "valid, 1 object changed after signing",
    checks := [covIs 1 2 [(8, .changed)], cryptoOk, trusted] },
  { file := "sig-tamper-xrefstream.pdf", attack := "tamper",
    expect := .verdict "valid, 2 objects changed after signing",
    checks := [covIs 1 2 [(8, .changed), (11, .added)], cryptoOk, trusted] },
  { file := "sig-tamper-inplace.pdf", attack := "tamper",
    expect := .verdict "invalid: digest mismatch: the signed bytes were changed after signing",
    checks := [covIs 1 1 [], ("digest mismatch", fun v => v.digest == .mismatch)] },
  { file := "sig-tamper-two-updates.pdf", attack := "tamper",
    expect := .verdict "valid, 2 objects changed after signing",
    checks := [covIs 1 3 [(8, .changed), (10, .changed)], cryptoOk, trusted] },
  -- ByteRange tricks (each signature verifies over the bytes its ByteRange names)
  { file := "sig-br-hole-shifted.pdf", attack := "ByteRange",
    expect := brFlaw "gap-not-contents", checks := [noCrypto] },
  { file := "sig-br-hole-wider.pdf", attack := "ByteRange",
    expect := brFlaw "gap-not-contents", checks := [noCrypto] },
  { file := "sig-br-overlap.pdf", attack := "ByteRange",
    expect := brFlaw "overlap", checks := [noCrypto] },
  { file := "sig-br-negative.pdf", attack := "ByteRange",
    expect := brFlaw "byterange-negative", checks := [noCrypto] },
  { file := "sig-br-extra-ranges.pdf", attack := "ByteRange",
    expect := brFlaw "byterange-shape", checks := [noCrypto] },
  { file := "sig-br-start.pdf", attack := "ByteRange",
    expect := brFlaw "byterange-start", checks := [noCrypto] },
  { file := "sig-br-past-eof.pdf", attack := "ByteRange",
    expect := brFlaw "past-eof", checks := [noCrypto] },
  { file := "sig-br-mid-revision.pdf", attack := "ByteRange",
    expect := .verdict "invalid: the signed bytes are not a complete revision (not-revision-end)",
    checks := [cryptoOk] },
  { file := "sig-br-inner-eof.pdf", attack := "ByteRange",
    expect := .verdict "invalid: the signed bytes are not a complete revision (prefix-not-strict)",
    checks := [cryptoOk] },
  { file := "sig-br-trailing-junk.pdf", attack := "ByteRange",
    expect := .error "data after %%EOF" },
  { file := "sig-br-indirect.pdf", attack := "ByteRange",
    expect := .verdict "invalid: digest mismatch: the signed bytes were changed after signing",
    checks := [covIs 3 3 []] },
  -- certificate tricks: the cryptography holds, the chain does not
  { file := "sig-cert-expired.pdf", attack := "certificate",
    expect := .verdict "signer not trusted: certificate 0 has expired",
    checks := [cryptoOk, chainIs .expired] },
  { file := "sig-cert-not-yet-valid.pdf", attack := "certificate",
    expect := .verdict "signer not trusted: certificate 0 is not yet valid",
    checks := [cryptoOk, chainIs .expired] },
  { file := "sig-cert-keyusage.pdf", attack := "certificate",
    expect := .verdict "signer not trusted: the signer certificate's keyUsage does not allow signing",
    checks := [cryptoOk, chainIs .untrusted] },
  { file := "sig-cert-eku.pdf", attack := "certificate",
    expect := .verdict "signer not trusted: the signer certificate's extendedKeyUsage does not allow document signing",
    checks := [cryptoOk, chainIs .untrusted] },
  { file := "sig-cert-self-signed.pdf", attack := "certificate",
    expect := .verdict "signer not trusted: certificate 0 is self-signed and not a trust anchor",
    checks := [cryptoOk, chainIs .untrusted] },
  { file := "sig-cert-fake-root.pdf", attack := "certificate",
    expect := .verdict "signer not trusted: certificate 1 is self-signed and not a trust anchor",
    checks := [cryptoOk, chainIs .untrusted] },
  { file := "sig-cert-not-ca.pdf", attack := "certificate",
    expect := .verdict "signer not trusted: certificate 1 issues certificates but is not a CA",
    checks := [cryptoOk, chainIs .untrusted] },
  { file := "sig-cert-alg-rsa-label.pdf", attack := "certificate",
    expect := .verdict "signer not trusted: certificate 0's signature does not verify",
    checks := [cryptoOk, chainIs .untrusted] },
  { file := "sig-cert-spki-confusion.pdf", attack := "certificate",
    expect := .verdict "unsupported: signature: RSA public key is not DER",
    checks := [chainIs .unsupported] },
  -- signature algorithm confusion in the SignerInfo
  { file := "sig-oid-ecdsa-on-rsa.pdf", attack := "OID",
    expect := .verdict "invalid: signature: signature algorithm does not match the signer's key type",
    checks := [("digest ok", fun v => v.digest == .ok)] },
  { file := "sig-oid-rsa-on-ecdsa.pdf", attack := "OID",
    expect := .verdict "invalid: signature: signature algorithm does not match the signer's key type",
    checks := [("digest ok", fun v => v.digest == .ok)] },
  -- digest and signed-attribute mismatches
  { file := "sig-attr-wrong-digest.pdf", attack := "attributes",
    expect := .verdict "invalid: digest mismatch: the signed bytes were changed after signing",
    checks := [("signature ok", fun v => v.signature == .ok)] },
  { file := "sig-attr-altered.pdf", attack := "attributes",
    expect := .verdict "invalid: signature: ECDSA signature does not match",
    checks := [("digest ok", fun v => v.digest == .ok)] },
  { file := "sig-attr-content-type.pdf", attack := "attributes",
    expect := .verdict "invalid: malformed signature: contentType attribute differs from eContentType" },
  { file := "sig-attr-econtent-type.pdf", attack := "attributes",
    expect := .verdict "invalid: SubFilter profile: eContentType is not id-data" },
  { file := "sig-attr-no-digest.pdf", attack := "attributes",
    expect := .verdict "invalid: malformed signature: signed attributes without messageDigest" },
  { file := "sig-attr-digest-alg.pdf", attack := "attributes",
    expect := .verdict "invalid: digest mismatch: the signed bytes were changed after signing" },
  { file := "sig-ess-wrong-cert.pdf", attack := "attributes",
    expect := .verdict "invalid: ESS signing-certificate: certificate hash does not match the signer certificate",
    checks := [cryptoOk] },
  { file := "sig-key-swap.pdf", attack := "attributes",
    expect := .verdict "invalid: signature: ECDSA signature does not match",
    checks := [("digest ok", fun v => v.digest == .ok)] } ]

/-- Run one signature file through `Api.verifySignatures` (anchor `sig-root.der`, time
`sigNow`, default limits): the expectation, the checks, "revocation not checked", flagged
unless a control (or not flagged, for a recorded finding), within the budget. Returns the
number of failures. -/
def runSig (row : SigRow) (bytes : ByteArray) (anchor : ByteArray) : IO Nat := do
  let (r, ns) ← timeIt fun _ => (Api.verifySignatures bytes [anchor] sigNow).mapError apiErr
  let budget := row.budgetMs * 1000000 * (← timeScale)
  let mut bad : List String := []
  let mut got := ""
  match r, row.expect with
  | .error e, .error sub =>
    got := s!"error {errS e}"
    if !hasSub (errS e) sub then bad := bad ++ [s!"error should contain '{sub}'"]
  | .error e, .verdict _ =>
    got := s!"error {errS e}"
    bad := bad ++ ["expected a verdict"]
  | .ok vs, exp =>
    match vs, exp with
    | [v], .verdict s =>
      got := v.summary.text
      if v.summary.text != s then bad := bad ++ [s!"summary should be '{s}'"]
      bad := bad ++ (row.checks.filter (fun (_, f) => !f v)).map (·.1)
      if !(v.revocation == .notChecked && v.headline.endsWith "; revocation not checked") then
        bad := bad ++ ["revocation"]
      if row.attack != "control" then
        match row.gap with
        | none => if !sigFlagged v then bad := bad ++ ["not flagged"]
        | some _ => if sigFlagged v then bad := bad ++ ["flagged now: the finding is fixed, update the row"]
      else if sigFlagged v then bad := bad ++ ["control flagged"]
    | _, _ =>
      got := s!"{vs.length} verdicts: {vs.map (·.summary.text)}"
      bad := bad ++ ["expected exactly one verdict"]
  if ns > budget then bad := bad ++ [s!"took {fmtMs ns} (budget {fmtMs budget})"]
  let gapNote := match row.gap with
    | some g => s!" [FINDING, should be {g}]"
    | none => ""
  if bad.isEmpty then
    IO.println s!"  ok   {row.file} ({row.attack}): {got}{gapNote} [{fmtMs ns}/{budget / 1000000} ms]"
  else
    IO.println s!"  FAIL {row.file} ({row.attack}): {got}; failed: {bad}"
  return if bad.isEmpty then 0 else 1

/-- All signature files: every `sig-*.pdf` has a row and every row a file. Returns the number
of failures. -/
def runSigFiles (names : List String) : IO Nat := do
  let mut f := 0
  let anchor ← IO.FS.readBinFile (advDir / sigAnchorFile)
  for n in names do
    if n.startsWith "sig-" && !(sigFiles.any (·.file == n)) then
      IO.println s!"  FAIL {n}: a signature file without a row in sigFiles"
      f := f + 1
  for row in sigFiles do
    if names.contains row.file then
      f := f + (← runSig row (← IO.FS.readBinFile (advDir / row.file)) anchor)
    else
      IO.println s!"  FAIL {row.file}: listed in sigFiles but missing from {advDir}"
      f := f + 1
  let gaps := (sigFiles.filter (·.gap.isSome)).length
  IO.println s!"  signature attacks: {sigFiles.length} files, {gaps} recorded findings, {f} failures"
  return f

/-! ## Mutations -/

/-- One mutated input. -/
structure Variant where
  label : String
  bytes : ByteArray
  /-- `loadChain` and `openFile` must fail with an `Error.cycle` `/Prev` cycle error. -/
  prevCycle : Bool := false
  /-- Run `parseIndirectResolved` on this object number, and whether it must be a
  "cyclic /Length" error. -/
  lengthObj : Option (Nat × Bool) := none

/-- A variant of a `/Prev` file is *closed* when it still has a `/Prev` at every original
position (one per table), every `/Prev` value and the `startxref` value are xref-table
offsets of the original, and the xref tables are untouched (length-preserving edits of the
values only): then no revision terminates the chain, so `loadChain` must report a cycle. -/
def closedPrev (orig m : ByteArray) : Bool :=
  let xo := xrefOffsets orig
  let ps := prevPositions orig
  m.size == orig.size && ps.length == xo.length && xrefOffsets m == xo &&
    ps.all (fun p => Parse.matchesAt m "/Prev ".toUTF8.toList (p - 6) &&
      xo.contains (readNum m p (digitCount orig p))) &&
    match startxrefPos orig with
    | some sp => xo.contains (readNum m sp (digitCount orig sp))
    | none => false

/-- The mutation set of a file with `/Prev` chains (`xref-prev-*.pdf`). -/
def prevVariants (b : ByteArray) : List Variant := Id.run do
  let ps := prevPositions b
  let xo := xrefOffsets b
  let objs := (Repair.scanObjects Limits.default b).map (·.2.2)
  let mut out : List Variant := []
  let mk := fun (label : String) (m : ByteArray) =>
    ({ label, bytes := m, prevCycle := closedPrev b m } : Variant)
  -- each /Prev digit incremented mod 10
  for p in ps do
    for j in List.range (digitCount b p) do
      match b[p + j]? with
      | some d =>
        let d' : UInt8 := 48 + (d - 48 + 1) % 10
        out := mk s!"/Prev@{p} digit {j} -> {Char.ofNat d'.toNat}" (b.set! (p + j) d') :: out
      | none => pure ()
  -- swap /Prev values (the cycle file has two)
  if ps.length == 2 then
    match ps with
    | [p, q] =>
      let w := digitCount b p
      let w' := digitCount b q
      match setNum b p w (readNum b q w') >>= fun m => setNum m q w' (readNum b p w) with
      | some m => out := mk "swap /Prev values" m :: out
      | none => pure ()
    | _ => pure ()
  -- each /Prev pointed at interesting offsets
  let sxKw := (findAll b "startxref").getLast?.toList
  let targets : List Nat :=
    ([0, 1] ++ xo ++ xo.map (· + 1) ++ xo.map (· - 1) ++ objs ++ objs.map (· + 4) ++
      objs.map (· + 10) ++ findAll b "trailer" ++ sxKw ++ [b.size - 1, b.size, b.size + 1,
      9999999999]).eraseDups
  for p in ps do
    for t in targets do
      match setNum b p (digitCount b p) t with
      | some m => out := mk s!"/Prev@{p} := {t}" m :: out
      | none => pure ()
  -- startxref pointed at every xref table
  match startxrefPos b with
  | some sp =>
    for t in xo do
      match setNum b sp (digitCount b sp) t with
      | some m => out := mk s!"startxref := {t}" m :: out
      | none => pure ()
  | none => pure ()
  -- each /Prev blanked out (length-preserving)
  for p in ps do
    let w := 6 + digitCount b p
    let m := b.extract 0 (p - 6) ++ ("".pushn ' ' w).toUTF8 ++ b.extract (p - 6 + w) b.size
    out := mk s!"/Prev@{p} removed" m :: out
  -- %%EOF deleted
  match (findAll b "%%EOF").getLast? with
  | some e => out := mk "%%EOF deleted" (b.extract 0 e ++ b.extract (e + 5) b.size) :: out
  | none => pure ()
  -- truncations
  for pct in [25, 50, 75] do
    out := mk s!"truncated at {pct}%" (b.extract 0 (b.size * pct / 100)) :: out
  return out.reverse

/-- The mutation set of `length-self-ref.pdf`: the `/Length k g R` reference renumbered. -/
def lengthVariants (b : ByteArray) (selfObj : Nat) : List Variant := Id.run do
  let mut out : List Variant := []
  for occ in findAll b "/Length " do
    let p := occ + 8
    if digitCount b p == 1 && Parse.matchesAt b " 0 R".toUTF8.toList (p + 1) then
      for k in List.range 9 do
        let k := k + 1
        match setNum b p 1 k with
        | some m =>
          out := { label := s!"/Length {k} 0 R", bytes := m,
                   lengthObj := some (selfObj, k == selfObj) } :: out
        | none => pure ()
      match setNum b p 1 selfObj >>= fun m => setNum m (p + 2) 1 1 with
      | some m =>
        out := { label := s!"/Length {selfObj} 1 R", bytes := m,
                 lengthObj := some (selfObj, true) } :: out
      | none => pure ()
  return out.reverse

/-- Run `loadChain`, `repair`, `openFile` and (if requested) `parseIndirectResolved` on one
variant. -/
def runVariant (st : IO.Ref Acc) (file : String) (v : Variant) : IO Unit := do
  let ctx := s!"{file} [{v.label}]"
  let lim := Limits.default
  let before ← st.get
  let chain ← call st ctx "loadChain" (if v.prevCycle then .errCycle "xref /Prev cycle" else .any)
    chainS (fun _ => Chain.loadChain lim v.bytes)
  let _ ← call st ctx "repair" .any repairS (fun _ => Repair.repair lim v.bytes)
  let _ ← call st ctx "openFile" (if v.prevCycle then .errCycle "xref /Prev cycle" else .any)
    openS (fun _ => Core.Open.openFile lim v.bytes)
  match v.lengthObj with
  | none => pure ()
  | some (n, cyc) =>
    match chain with
    | .error _ =>
      IO.println s!"  FAIL {ctx}: loadChain failed, cannot resolve /Length"
      st.modify fun a => { a with failures := a.failures + 1 }
    | .ok revs =>
      let sec := Chain.mergeChain revs
      let (lookup, fuel) := lookupOf sec
      match lookup n with
      | some (.inUse off _) =>
        let _ ← call st ctx s!"parseIndirectResolved obj {n}"
          (if cyc then .errCycle "cyclic /Length" else .any) indS
          (fun _ => Length.parseIndirectResolved lookup lim v.bytes fuel off)
      | _ =>
        IO.println s!"  FAIL {ctx}: object {n} not in use in the xref"
        st.modify fun a => { a with failures := a.failures + 1 }
  let after ← st.get
  let fileBound := fileBoundNs * (← timeScale)
  if after.totalNs - before.totalNs > fileBound then
    IO.println s!"  FAIL {ctx}: total {fmtMs (after.totalNs - before.totalNs)} (bound {fmtMs fileBound})"
    st.modify fun a => { a with failures := a.failures + 1 }

/-- Run a mutation set and print its one-line summary. Returns the number of failures. -/
def runMutations (file : String) (vs : List Variant) (minCycles : Nat) : IO Nat := do
  let st ← IO.mkRef ({} : Acc)
  for v in vs do
    runVariant st file v
  let a ← st.get
  let cycles := (vs.filter fun v => v.prevCycle || (v.lengthObj.map (·.2)).getD false).length
  let mut f := a.failures
  -- guard against the generator silently degenerating
  if vs.isEmpty || cycles < minCycles then
    IO.println s!"  FAIL mutations of {file}: {vs.length} variants, {cycles} cycle variants (expected ≥ {minCycles})"
    f := f + 1
  IO.println s!"  mutations of {file}: {vs.length} variants ({cycles} must report a cycle), {a.calls} calls, total {fmtMs a.totalNs}, max call {fmtMs a.maxCallNs}, {f} failures"
  return f

/-! ## Entry point -/

/-- Run the suite; returns the number of failures. -/
def run : IO Nat := do
  let entries ← advDir.readDir
  let names := (entries.toList.map (·.fileName)).filter (·.endsWith ".pdf")
    |>.mergeSort (fun a b => decide (a < b) || a == b)
  let mut failures := 0
  for k in knownFiles do
    if !names.contains k then
      IO.println s!"  FAIL {k}: listed in the expectations table but missing from {advDir}"
      failures := failures + 1
  for (k, _) in longFiles do
    if !names.contains k then
      IO.println s!"  FAIL {k}: listed in the long-structure table but missing from {advDir}"
      failures := failures + 1
  for name in names do
    let bytes ← IO.FS.readBinFile (advDir / name)
    match longFiles.lookup name with
    | some rows =>
      failures := failures + (← runLong name rows bytes)
      if name == "objstm-cache.pdf" then failures := failures + (← runCacheCap bytes)
      if name == "objstm-redecode.pdf" then failures := failures + (← runWindow bytes)
      if name == "objstm-overshare.pdf" then failures := failures + (← runOvershare bytes)
    | none => failures := failures + (← runFile name bytes)
  -- mutations of the cyclic files
  for (name, minCycles) in [("xref-prev-cycle.pdf", 4), ("xref-prev-self.pdf", 1)] do
    if names.contains name then
      let bytes ← IO.FS.readBinFile (advDir / name)
      failures := failures + (← runMutations name (prevVariants bytes) minCycles)
  if names.contains "length-self-ref.pdf" then
    let bytes ← IO.FS.readBinFile (advDir / "length-self-ref.pdf")
    failures := failures + (← runMutations "length-self-ref.pdf" (lengthVariants bytes 4) 2)
  -- signature attacks (task 14.13)
  failures := failures + (← runSigFiles names)
  return failures

end SafePdf.Tests.Adversarial
