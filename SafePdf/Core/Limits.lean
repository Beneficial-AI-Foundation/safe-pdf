/-!
# Resource limits (Plan.md §4 S3, §10)

The explicit limits `L` under which the core guarantees bounded memory and time.
Every layer takes a `Limits` value; exceeding one yields `Error.limitExceeded`.
-/

namespace SafePdf

/-- Explicit resource limits for the verified core. All sizes are in bytes. -/
structure Limits where
  /-- Maximum input file size. -/
  maxInputBytes : Nat := 1 <<< 30
  /-- Maximum decompressed bytes per stream. -/
  maxDecodedStreamBytes : Nat := 256 <<< 20
  /-- Maximum total decompressed bytes per document (the decoded-bytes budget a call starts
  from, `Filter.Budget.init`). Also the most a call's object-stream window may hold (task 13.53,
  `Core.Doc.ObjStmWin`): each of the `N` containers of a document gets `1/N` of it for the
  duration of one call (`Core.Doc.Doc.withWindow`). Since task 13.57 the viewer paths
  (navigation, text, rendering, annotations: `Core.Doc.Doc.getObjectV`) decode a container under
  that share (`Core.Doc.shareLimits`: output cap three quarters of it, member count a 512th),
  so the containers a call decodes output at most this many bytes in all; a container that needs
  more is `limitExceeded` in those paths (the writer still reads it). -/
  maxDecodedTotalBytes : Nat := 1 <<< 30
  /-- Maximum image area in pixels. -/
  maxImagePixels : Nat := 1 <<< 28
  /-- Maximum nesting depth of arrays/dictionaries in the object parser. -/
  maxObjectDepth : Nat := 256
  /-- Maximum number of indirect objects. -/
  maxObjects : Nat := 8388607
  /-- Maximum form XObject / Type 3 / pattern nesting (Plan.md §5.2). -/
  maxXObjectDepth : Nat := 32
  /-- Maximum `q` nesting depth in a content stream. -/
  maxGStateDepth : Nat := 256
  /-- Maximum content-stream operators per page. -/
  maxOpsPerPage : Nat := 10000000
  /-- Maximum number of revisions (cross-reference sections) followed along the trailer
  `/Prev` chain of incremental updates (Plan.md §5.2, ISO 32000-2 §7.5.6). Termination of the
  chain walk does not depend on it (the visited set bounds it by the input size); it caps the
  work at `maxRevisions` table parses. Excess yields `Error.limitExceeded .revisions`. -/
  maxRevisions : Nat := 4096
  /-- Maximum number of failed object-parse attempts during the repair scan (Plan.md §5.4).
  After that many failures the scan stops parsing but still records object headers, bounding
  its worst-case time by `O(maxRepairFailures · input size)`. Exhausting it is not an error:
  repair is best-effort, so no `LimitKind` corresponds to it. -/
  maxRepairFailures : Nat := 256
  /-- Maximum number of filters in one stream's `/Filter` chain (ISO 32000-2 §7.3.8.2,
  Plan.md §4 S3). Real files use at most 2–3; the cap bounds the work of one chain at
  `maxFilters` decoding stages, so a chain allocates at most
  `maxFilters · maxDecodedStreamBytes` bytes (`Core.Filter.produced_le_maxFilters`). Excess
  yields `Error.limitExceeded .filters`. -/
  maxFilters : Nat := 8
  /-- Maximum number of `/CharStrings` entries in one embedded font program (Plan.md §6
  Phase 6; task 6.3, `Core.Font.Type1.parse`). Real Type 1 fonts have a few hundred glyphs
  (CJK-free); the cap bounds the per-font charstring work at `maxFontGlyphs · glyphFuel`
  steps. Excess yields `Error.limitExceeded .fontGlyphs`. -/
  maxFontGlyphs : Nat := 4096
  /-- Upper bound (exclusive) on subroutine indices in one embedded font program's `/Subrs`
  (task 6.3); for CFF (task 6.2b) the maximum number of entries of a Global or local Subrs
  INDEX. The Type 1 subroutine table is allocated with `max index + 1` entries, so the cap bounds
  that allocation. Excess yields `Error.limitExceeded .fontSubrs`. -/
  maxFontSubrs : Nat := 32768
  /-- Maximum number of operators and operands one glyph's charstring program may execute,
  subroutine calls included (task 6.3, `Core.Font.Type1.evalGlyph`; task 6.2b,
  `Core.Font.CFF.evalGlyph`). A glyph that runs out is
  **rejected** (listed in `Font1.rejected`, its advance unknown), not fatal to the font, so no
  `LimitKind` corresponds to it (like `maxRepairFailures`). -/
  glyphFuel : Nat := 20000
  /-- Maximum number of form XObject expansions per page (Plan.md §5.2; task 5.2b,
  `Core.Content.Run`). Bounds "billion laughs" form trees that are acyclic and within
  `maxXObjectDepth` but fan out exponentially. Further form `Do`s are skipped with a warning
  (the page still renders what it has, as for `maxOpsPerPage` truncation), so no `LimitKind`
  corresponds to it. -/
  maxFormsPerPage : Nat := 100000
  /-- Maximum number of charstrings (CharStrings INDEX count) in one embedded CFF font program
  (task 6.2b, `Core.Font.CFF.parse`). Separate from `maxFontGlyphs` (Type 1): CID-keyed CFF
  fonts of CJK text legitimately have tens of thousands of glyphs, so the default is the
  format's own 16-bit bound, and the per-font charstring work is bounded by `fontFuel`
  instead of `maxCFFGlyphs · glyphFuel`. Excess yields `Error.limitExceeded .fontGlyphs`. -/
  maxCFFGlyphs : Nat := 65535
  /-- Maximum number of charstring interpreter steps for **all** glyphs of one CFF font
  together (task 6.2b, `Core.Font.CFF.evalList`; default 2²⁵). Once it is spent the remaining
  glyphs are **rejected** (their advances unknown), not fatal to the font, so no `LimitKind`
  corresponds to it (like `glyphFuel`). -/
  fontFuel : Nat := 1 <<< 25
  /-- Maximum number of Font DICTs in a CID-keyed CFF font's `FDArray` (task 6.2b; FDSelect
  stores one byte per entry, so real fonts have at most 256). Excess yields
  `Error.limitExceeded .fontDicts`. -/
  maxFontDicts : Nat := 256
  /-- Maximum number of chords one cubic Bézier segment is flattened into (task 7.2a,
  `Core.Raster.Fill.segCount`; values below 1 act as 1). Makes the edge count of a flattened
  path data-independent: at most `curveSegCap · #segments + 1` edges
  (`Fill.flatten_size_le`). A curve that would need more chords for the flattening tolerance
  is flattened **coarser** (a documented degradation: the error bound `Fill.flatten_err_tol`
  then holds only under the cap condition of `Fill.segCount_tol_of_cap`), so no `LimitKind`
  corresponds to it. At the default tolerance (0.1 px) 512 chords suffice for curves whose
  control polygon spans up to roughly 10⁵ pixels. -/
  curveSegCap : Nat := 512
  /-- Device coordinates are clamped to `±coordLimit` subpixel units (`1/256` px; default
  `2³⁰`, about 4.2 million pixels) when a page-space path is mapped to the device
  (`Core.Raster.Fill.ofContentPath`, the stroker's offsets). Far beyond any window, it keeps
  the integers of the crossing computation moderate. Clamping only moves points that are
  millions of pixels off-screen (a documented degradation), so no `LimitKind` corresponds to
  it. -/
  coordLimit : Nat := 1 <<< 30
  /-- Maximum number of dash steps (element changes along the path) per stroked path (task
  7.2b, `Core.Raster.Stroke.strokeDPath`). The steps are estimated exactly before walking;
  a path whose estimate exceeds the cap is stroked **solid** instead (a documented
  degradation, as MuPDF ignores dash patterns that are too fine), so no `LimitKind`
  corresponds to it. Bounds the stroke edges (`Stroke.strokeEdges_size_le`). -/
  maxDashSteps : Nat := 100000
  /-- Maximum number of chords per quarter of the pen ellipse (task 7.2b,
  `Core.Raster.Stroke.arcCount`; values below 1 act as 1). Every emitted stroke polygon has
  at most `4 · arcSegCap` vertices. A wider pen than the cap resolves is drawn as a
  **coarser** polygon (documented degradation), so no `LimitKind` corresponds to it. -/
  arcSegCap : Nat := 64
  /-- Maximum page width and height in pixels of a rendered page (task 7.2c,
  `Core.Raster.Clip.pageSize`). The default `16384` keeps the pixel count at
  `16384² = 2²⁸ = maxImagePixels`. A page that would be larger at the requested zoom is
  **cropped** to its top-left `maxPageSide × maxPageSide` pixels (documented degradation: the
  viewer can still show the page at that zoom, scrolled), so no `LimitKind` corresponds to
  it. -/
  maxPageSide : Nat := 16384
  /-- Maximum number of cached clip masks per rendered page (task 7.2c,
  `Core.Raster.Clip.ClipCache`). A pure performance knob: an evicted mask is recomputed when
  needed (the work bound `Clip.renderItemsCounted_steps_le` charges every clip as if
  uncached), so it never changes the output and no `LimitKind` corresponds to it. Memory:
  at most `clipCacheSize` masks of at most one page each. -/
  clipCacheSize : Nat := 16
  /-- Maximum marked-content nesting (`BMC`/`BDC` … `EMC`, ISO 32000-2 §14.6) the interpreter
  tracks per content stream (task 6.8d, `Interp.markOp`). Deeper sequences are only counted
  (so their `EMC`s still match) and their `/ActualText` is ignored; no `LimitKind`
  corresponds to it (never an error). -/
  maxMarkedDepth : Nat := 256
  /-- Maximum number of form XObjects whose tokenized content the content runner caches per
  page run (task 7.9b, `Core.Content.Run.FormCache`; a form drawn many times, e.g. a plot
  marker, is decoded and tokenized once). A pure performance knob: a form that does not fit
  is decoded again at each `Do`, as without the cache, so no `LimitKind` corresponds to it. -/
  maxFormCacheEntries : Nat := 256
  /-- Maximum total decoded size in bytes of the forms in the runner's per-page cache (task
  7.9b; the cached operators are linear in it). A form that does not fit is not cached (no
  error, no `LimitKind`). -/
  maxFormCacheBytes : Nat := 16 <<< 20
  /-- Maximum number of optional content groups read from `/OCProperties /OCGs` (ISO 32000-2
  §8.11.4.2, task 9.r11a, `Core.Doc.OptionalContent.read`); further groups are ignored (their
  content is visible, as an unknown group). Never an error, no `LimitKind`. -/
  maxOCGroups : Nat := 4096
  /-- Fuel for optional content visibility (task 9.r11a, `Core.Doc.OptionalContent.visible`):
  the nesting depth of visibility expressions (`/VE`, §8.11.2.2) and references followed, and
  of nested `/Order` arrays. Exhausted fuel means visible. Never an error, no `LimitKind`. -/
  maxOCDepth : Nat := 32
  /-- **Render work allowance, per page pixel** (task 13.4b, `Core.Raster.Clip.RState.limit`):
  the counted steps (`RState.steps`, the quantity `Clip.renderItemsCounted_steps_le` and
  `Fill.fillEdgesCounted_steps_le` bound) one page render may spend are
  `max renderStepFloor (renderStepFactor · W · H)` for a page of `W × H` pixels at the
  requested zoom (`Limits.renderAllowance`). Default 128: Letter at 72 dpi gets 62,042,112,
  2.13 times the heaviest corpus page since stroke fills are charged (task 13.46;
  `docs/render-work-calibration.md`); the allowance is per
  pixel because a page's work grows with its area. Once the allowance is spent the render
  stops after the current inner unit (one clip-mask level or one fill, `Clip.clipMaskC`): the
  pixels so far are returned marked incomplete (`Glyph.renderDocPagePartial`), and
  `Api.renderPage` answers `limitExceeded .renderWork`. -/
  renderStepFactor : Nat := 128
  /-- **Floor of the render work allowance** in counted steps (task 13.4b; default 2²⁰, one
  Letter full-page fill), so that tiny pages stay workable. See `renderStepFactor`. -/
  renderStepFloor : Nat := 1 <<< 20
  /-- **Object-stream cache cap** in bytes (task 13.43, `Core.Doc.ObjStmIdx`): the most memory
  the document-lifetime cache of decoded object-stream containers may hold (`Doc.getObjectC`,
  used by navigation, text and rendering). A container is charged its decoded bytes plus 128
  bytes per header entry for its constant-time index (`Core.Doc.objStmCost`). Each of the `N`
  containers of a document gets an equal share of `maxCachedObjStmBytes / N`; a decode over its
  share is not kept, so the cache holds at most this many bytes (`Core.Doc.Doc.objs_held_le`);
  such a container is decoded again once per call into the call's window (task 13.53; in the
  viewer paths every container that decodes fits its window share, task 13.57; the writer's
  plain fetch decodes one over that share again at every fetch). A pure memory knob: it never changes a result, so no
  `LimitKind` corresponds to it. Default 64 MiB: every corpus container is kept; the most any
  corpus file needs under the equal share is 1,827,600 bytes (48 containers, the largest charged
  38,075 bytes; 280,198 decoded bytes, 837,766 charged, in all), a 36-fold margin. -/
  maxCachedObjStmBytes : Nat := 64 <<< 20
  /-- **Maximum DER nesting depth** (task 14.1, `Core.Der.parsePrefixIn`): constructed values
  (SEQUENCE, SET, constructed context tags) may nest at most this deep; a primitive has depth 0
  (`Spec.Der.depth`). The deepest structure the signature path reads, a certificate extension
  inside a timestamp token inside an unsigned attribute of a CMS `SignedData`, nests about 17
  deep; the default leaves a wide margin and bounds the decoder's recursion. Excess is the
  decoder's `DerError.depth` (the signature verdict reports it), not an `Error`. -/
  maxDerDepth : Nat := 64
  /-- **Maximum size in bytes of one decoded DER value** (task 14.1, `Core.Der.parsePrefixIn`),
  checked from its header before anything inside it is decoded. The decoded tree holds at most
  one node per two bytes, about 72 bytes of heap per node, so the default 4 MiB bounds one tree
  at about 150 MB. Signature `/Contents` are typically 8–64 KiB (a few hundred KiB with embedded
  revocation data). Excess is the decoder's `DerError.tooLarge`, not an `Error`. -/
  maxDerBytes : Nat := 4 <<< 20
  /-- **Maximum certificates on a chain** (task 14.5, `Core.Sig.X509.buildChain`), signer and
  trust anchor included (values below 1 act as 1). Real document-signing chains have 2–4;
  the bound caps chain building at `maxCertChain · (anchors + bag)` signature checks. A path
  that would be longer is reported as an `unsupported` chain (`Reason.chainTooLong`), not an
  `Error`. -/
  maxCertChain : Nat := 10
  /-- **Maximum number of field nodes visited** when harvesting signature fields from
  `/AcroForm /Fields` (task 14.7, `Core.Sig.Coverage.harvest`; moved here by task 14.15), and the
  most `/Kids` entries (and top-level `/Fields` entries) taken from one array. Further nodes are
  not visited (their signatures are not reported), so no `LimitKind` corresponds to it. -/
  maxSigNodes : Nat := 1000
  /-- **Maximum `/Kids` depth** below `/AcroForm /Fields` followed when harvesting signature
  fields (task 14.7, `Core.Sig.Coverage.harvestGo`; moved here by task 14.15). Deeper kids are
  not visited; never an error, no `LimitKind`. (The annotation layer's `/Parent` bound is the
  separate constant `Core.Annot.maxFieldDepth`.) -/
  maxSigFieldDepth : Nat := 32
  /-- **Maximum certificates in a signature's certificate bag** (task 14.17,
  `Core.Sig.X509.buildChain`/`verifyChainDer`). Real CMS bags hold the signer and its chain,
  2–10 certificates. Chain building tries every same-name bag certificate at each of up to
  `maxCertChain` steps, so the bound caps it at `maxCertChain · (anchors + maxCertBag)`
  signature checks. A larger bag is not searched: the chain is reported `unsupported`
  (`Reason.tooManyCertificates`), not an `Error`. -/
  maxCertBag : Nat := 32
  /-- **Maximum trust anchors in one `verifySigs` request** (task 14.9,
  `Shell.Worker.Protocol.anchorsOk`): the shells pass the certificates of the user's anchor
  directory (or the Keychain export) to the document worker as request data; a request with more
  is refused by the client before it is sent and by the worker before any is parsed. Chain
  building costs at most `maxCertChain · (anchors + maxCertBag)` signature checks, so this also
  bounds the verdict's work. A real anchor set holds a few to a few hundred certificates; the
  operating systems' whole root stores hold about 150. Not a parse limit: no `LimitKind`. -/
  maxSigAnchors : Nat := 1024
  /-- **Maximum total bytes of the trust anchors in one `verifySigs` request** (task 14.9,
  `Shell.Worker.Protocol.anchorsOk`; the sum of the DER sizes). Default 8 MiB: 1,024 anchors of
  8 KiB, several times a typical root certificate (1–2 KiB). With `maxSigAnchors` it keeps the
  request far below `requestCap` (`Protocol.default_verifySigs_room`). No `LimitKind`. -/
  maxSigAnchorBytes : Nat := 8 <<< 20
  deriving Repr, Inhabited

namespace Limits

/-- The default limits. -/
def default : Limits := {}

/-- The render work allowance in counted steps of a `W × H` pixel page (task 13.4b):
`max renderStepFloor (renderStepFactor · W · H)`. -/
def renderAllowance (l : Limits) (W H : Nat) : Nat :=
  max l.renderStepFloor (l.renderStepFactor * (W * H))

end Limits

end SafePdf
