# Render work allowance: calibration (task 13.4a)


> **Update 2026-12-05 (task 13.46):** strokes are now charged their outline fill, so the per-page step
> counts in the tables below (measured before 13.46) understate stroke-heavy pages. Re-measured with
> `scripts/corpus/render-work.py` after 13.46: the heaviest corpus page is still arxiv-2307.09288 p25,
> now about **29.08M steps at 72 dpi** (was 15,288,090) and about **55.8M at 144 dpi** (was 35,904,099); the
> default allowance (128 steps per page pixel, floor 2^20) still leaves **2.13×** headroom at 72 dpi
> (Letter: 62,042,112) and **4.44×** at 144 dpi, and **0 corpus pages hit it** at either dpi.

Read-only spike for row 13.4: what the renderer's counted work is over the corpus, in the two
candidate units, and what that says about the unit, the default and the caller's view of a
stopped page. Nothing under `SafePdf/` changed. No time is measured: counted work is
deterministic (two full runs, with and without `--check`, printed identical numbers).

## What is measured

* **steps**: `RState.steps` of the final state of `Glyph.renderItems`, i.e. the quantity that
  `renderItemsCounted_steps_le` (`Core/Raster/Clip.lean`: at most the sum of `itemCost`),
  `fillEdgesCounted_steps_le` (`Core/Raster/Fill.lean`: at most `h · (S·E + w + 1)`) and the
  per-kind lemmas (`renderImage_steps_le`, ...) bound. It counts clip-mask levels (rasterizer
  rows plus mask area), fills, glyph masks, compositing (`r.width · r.height` per paint),
  images, shadings, tiling cells and Type 3 glyphs. The page's front half (`renderDocPage`
  up to `renderPage`) is repeated in the tool because `renderDocPage` returns only the image;
  `--check` verified the repeated pipeline paints the same image: **equal on 2,450 of 2,450
  pages**.
* **pixels**: pixels written: the area of every coverage mask built (each clip level's fill
  mask and its intersection, each fill, glyph and stroke mask) plus the area composited. It is
  `steps` without the rasterizer's edge-walking term `S · E` per row. No counter for it exists
  in the library; it comes from a replay of the top-level display items with the same
  functions (`clipMaskC`'s recursion on the real `ClipCache`, `fillCounted`, `runMasks`, the
  page stroker). Items that are not fills, strokes or glyph runs (images, shadings) and the
  Type 3 or pattern-coloured items are charged their real `steps` delta in both units.
  The replay's step total equals the real `steps` on **2,397 of 2,450 pages**; the other 53
  all have transparency groups (replay lower, by up to 45%; cause not investigated), so
  `pixels` is a lower bound there and `steps` is the authoritative number.
* Corpus: `/home/agent/workspace/safe-pdf/corpus/files`, 81 files (74 arXiv, 6 NTSB, 1 USCIS),
  **2,450 pages, 0 render errors**, page 1 to last, default `Limits`, no user rotation, no
  optional-content state, substitute fonts as the inspector loads them. 155 pages contain Type
  3 or pattern-coloured items, 150 pages have transparency groups (3 with soft masks).
* Not in the counter in either unit: the stroker's own work (a stroke is charged only its
  composite rectangle) and the transparency driver's layer buffers (the file counts no steps).
  `page-long-stroke` and `stroke-zigzag-10000` below show the first: 10,000 segments cost the
  same counted work as one line.

## Corpus, 72 dpi (Letter pages are 612 x 792 = 484,704 px; 1,662 of 2,450 pages)

| unit | max | p99 | p95 | median | total |
|---|---:|---:|---:|---:|---:|
| steps | 15,288,090 | 3,004,353 | 1,925,879 | 899,045 | 2,481,533,953 |
| pixels | 9,771,912 | 2,666,300 | 1,561,173 | 262,934 | 1,377,071,437 |

Five heaviest pages by steps (pixels in the last column):

| steps | page | size | items | pixels |
|---:|---|---|---:|---:|
| 15,288,090 | arxiv-2307.09288 p25 | 612x792 | 109,969 | 5,200,016 |
| 9,175,408 | arxiv-1706.03762 p15 | 612x792 | 3,036 | 9,771,912 |
| 6,977,903 | arxiv-0812.0001 p9 | 612x792 | 2,388 | 8,623,208 |
| 6,950,803 | arxiv-1706.03762 p14 | 612x792 | 3,285 | 7,100,602 |
| 6,058,905 | arxiv-1807.06209 p61 | 596x842 | 738 | 3,462,012 |

Five heaviest pages by pixels: arxiv-1706.03762 p15 (9,771,912), arxiv-0812.0001 p9
(8,623,208), arxiv-1706.03762 p14 (7,100,602), arxiv-2307.09288 p25 (5,200,016),
arxiv-2210.00002 p31 (5,139,580).

Steps per page pixel: median 1.84, p99 6.08, max 31.54 (arxiv-2307.09288 p25). steps/pixels
per page: median 3.31, max 5.38 (min 0.51: strokes count their mask in pixels but only the
composite in steps; 88 pages have steps < pixels).

## Corpus, 144 dpi (same 2,450 pages, 0 errors)

| unit | max | p99 | p95 | median | total |
|---|---:|---:|---:|---:|---:|
| steps | 35,904,099 | 9,994,300 | 6,109,659 | 1,863,523 | 6,582,076,602 |
| pixels | 38,538,906 | 10,433,090 | 5,842,440 | 878,888 | 5,034,971,742 |

Heaviest by steps: arxiv-2307.09288 p25 (35,904,099), arxiv-1706.03762 p15 (34,537,933),
arxiv-0812.0001 p9 (26,164,569), arxiv-1706.03762 p14 (25,831,066), arxiv-1807.06209 p61
(21,681,110). Heaviest by pixels: arxiv-1706.03762 p15 (38,538,906), arxiv-0812.0001 p9
(34,008,438), arxiv-1706.03762 p14 (27,913,900), arxiv-2210.00002 p31 (19,974,610),
arxiv-2307.09288 p25 (17,898,586).

Per page the work grows by 1.03x to 3.98x (median 2.08x) when the area grows 4x: the
edge-walking term and the per-item terms do not scale with the area. The largest steps per
page pixel falls from 31.54 (72 dpi) to 18.52 (144 dpi).

## Synthetic inputs (generated by `render-work.py --synthetic DIR`, Letter page)

| input | 72 dpi steps | 72 dpi pixels | 144 dpi steps | 144 dpi pixels |
|---|---:|---:|---:|---:|
| clip-stack-2000 (2,000 stacked `re W n`, one fill at the end) | 1,448,339,178 | 1,435,859,832 | 5,758,731,946 | 5,733,791,272 |
| clip-stack-2000-fills (a full-page fill after each of 2,000 clips) | 2,895,684,000 | 2,870,736,000 | 11,513,524,000 | 11,463,664,000 |
| full-page-fill (one) | 976,536 | 969,408 | 3,891,888 | 3,877,632 |
| full-page-fills-1000 | 976,536,000 | 969,408,000 | 3,891,888,000 | 3,877,632,000 |
| page-long-stroke (`0 0 m 612 792 l S`) | 484,704 | 969,408 | 1,938,816 | 3,877,632 |
| stroke-zigzag-10000 (10,000 segments) | 484,704 | 969,408 | 1,938,816 | 3,877,632 |
| sliver-fill-5000 (one fill, 5,000 slivers 0.05 pt wide, full height) | 32,631,192 | 950,400 | 67,163,184 | 3,801,600 |

Against the largest corpus page (15,288,090 steps at 72 dpi, 35,904,099 at 144): clip-stack
94.7x and 160x, full-page-fills-1000 63.9x and 108x. The two units rank the corpus and the clip
and fill inputs alike (within 1.01x of each other on them); they differ on the sliver fill,
where one item has about 10,000 edges active on every row: 32.6M steps against 0.95M pixels
(34x), because the edge-walking term `h · S · E` is not pixels.

## Proposal

**(1) Unit: steps.** Reasons: it is what `renderItemsCounted_steps_le` and the per-kind lemmas
already bound, with no new counter and no new proof obligation on the definition; it contains
the edge-walking term, which the sliver fill shows is real work that pixels cannot see (and
`fillEdgesCounted_steps_le` is `h · (S·E + w + 1)`, an a-priori bound known from the edge
count and the mask rectangle before any row is walked); it already charges images, shadings,
tiling and Type 3 work in the same currency. Pixels separate the corpus from the attacks no
better (1.01x apart on them) and would need a counter built into every painter. Caveat that
holds for both units and is for 13.4b to settle: strokes are charged only their composite
(add the stroker's own work, or document that it is bounded separately by 7.2b's bound and
`maxDashSteps`).

**(2) Default allowance: `renderStepFactor = 128` steps per page pixel** (a field of `Limits`),
allowance `max 2^20 (128 · W · H)` for a page of `W x H` pixels (the floor, one Letter
full-page fill, keeps tiny pages workable). Numbers: Letter at 72 dpi gets 62,042,112
(4.06x the largest corpus page, 15,288,090), A4 at 72 dpi 64,234,496 (`128 · 501,832`),
Letter at 144 dpi 248,168,448 (6.91x the 144 dpi maximum, 35,904,099). **0 of
2,450 corpus pages hit it at 72 dpi and 0 at 144 dpi**; the tightest margin is the page with
31.54 steps per pixel at 72 dpi (4.06x). Why per pixel: the work of a corpus page grows with
the area (1.03x to 3.98x per 4x area), so a constant tuned at 72 dpi (the nearest power of
two above 4x the maximum is 2^26 = 67,108,864, 4.39x) leaves only 1.87x at 144 dpi and less
beyond; a constant tuned at the largest zoom lets a Letter page at 72 dpi spend many times
the corpus maximum. Against the inputs (Letter, 72 dpi, allowance 62.0M): a full-page-fills
file stops after about 63 fills (of 1,000: 15.7x over), clip-stack-2000-fills after about 43
levels with their fills (46.7x over), sliver-fill-5000 (32.6M) is under it. Margins and the corpus: the corpus
is 74 arXiv papers, 6 NTSB reports and 1 USCIS form (text, Type 3 bitmap fonts, vector
figures, few images); a map, CAD or scanned-image corpus would have heavier pages, so 128 is
a first value for papers and reports, not a measured bound for all documents, and `Limits`
lets an embedder raise it.

Two findings the allowance's design must respect (13.4b):

* **The check must sit inside an item's clip mask and fill, not only between items.**
  `clip-stack-2000.pdf` (the 2,000 clips and one fill at the end) is a single item whose clip
  list costs 1,448,339,178 steps (`clipCost`): a check between items would still let it run to
  the end. Charge per clip level (the recursion of `clipMaskC` stops when the allowance is
  spent) and per fill, so the render's work is at most the allowance plus one level or one fill
  (the second is up to `h · (S · E + w + 1)`: 32.6M for the sliver fill, about 6.5G for the
  same shape with a million slivers: this is arithmetic from the bound, not run; the a-priori
  bound is known after flattening, so the fill can be refused before its rows are walked).
  The theorem "work is at most the allowance plus one item's" of the row is too weak for the
  clip stack and should be stated per operation.
* **A hit must not depend on the cache.** `clipMaskC` charges 0 on a cache hit; the counter is
  what the renderer already charges, so a hit costs nothing and the bound stays a bound on
  work done.

**(3) What the caller sees when the allowance is hit.** Recommended: `limitExceeded` **and**
the pixels so far, marked as incomplete, never silent (the precedent is the op and form
limits, where the page "still renders what it has"). The core returns the image and the stop
reason together; each layer then decides:

* `Api.renderPage` keeps its signature `Except Error Image` and returns
  `.error (.pdf (.limitExceeded .renderWork))` (a new `LimitKind`, with its string in
  `Shell/Views/Common.renderLimitKind`), so `renderPage_size` still reads "ok means a complete
  page"; a new `Api.renderPagePartial` returns the image and whether it is complete, for
  clients that want to show something. The existing library callers see an error.
* Worker protocol: today `pageError` turns an error into `Response.error .pageFailed message`,
  which already carries a limit error with no protocol change (the error-only variant costs
  nothing there). For partial images add `Response.image` a completeness flag or a new variant
  (`partialImage`, new codec tag, round-trip test in `Protocol`); the response cap and
  `renderPage_size` apply unchanged (`4 · w · h` bytes).
* Viewers: the Tk viewer caches `Except Error Image` per page and shows an error text in place
  of the page; with a partial image it shows the raster and a status-line or banner message
  ("page too complex, drawn partly") and does not retry it (a retry is deterministic); the
  macOS/FFI shell and the inspector (`--view raster` JSON: `status` gets a third value) need
  the same flag. Error-only is the cheaper first step (no protocol change, one `LimitKind`,
  one string, the viewers' existing error page); the flag is the recommended end state.

Fallback if partial images are not wanted: error only, `limitExceeded .renderWork`; no
protocol, API or viewer-type change; the consequence is that a page with a legitimately heavy
section shows no page at all instead of most of it.

## Reproducing

    lake build
    python3 -I scripts/corpus/render-work.py --corpus CORPUS_DIR --dpi 72 --check --jobs 3
    python3 -I scripts/corpus/render-work.py --corpus CORPUS_DIR --dpi 144 --jobs 3
    python3 -I scripts/corpus/render-work.py --synthetic /tmp/rw-synth --dpi 72   # then 144

`render-work.py` compiles `scripts/corpus/RenderWork.lean` by hand (`lake env lean -c`, the
built `.c.o.export` objects in an archive, `lake env leanc`) into a temporary directory:
no lakefile line is needed. Interpreted, `lake env lean --run scripts/corpus/RenderWork.lean
FILE DPI` gives the same numbers. A lakefile entry (not added here; the lakefile belongs to task 13.10) would replace the
manual build:

    lean_exe renderwork where
      srcDir := "scripts/corpus"
      root := `RenderWork
