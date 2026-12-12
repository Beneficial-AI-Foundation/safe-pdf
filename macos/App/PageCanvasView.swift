// PageCanvasView.swift — the pages, laid out by safepdf_view_layout and drawn from renders
// (tasks 11.3b, 11.3c1, 11.3c2). Plan.md §6 Phase 11; docs/macos-design.md §1 (zoom model, rotation,
// C2 anchoring), §2 (NSScrollView page area, dark canvas around paper-white pages, sharp image
// cross-fades over the scaled one) and §3 decision 4 (renders through the worker, callbacks on
// the main queue).
//
// Layout input: each page's exact CropBox and /Rotate (safepdf_doc_page_geom), the zoom choice
// (Toolbar.ZoomChoice), the user's rotation and the view modes (task 11.3c2: page or vertical
// scrolling, no / odd / even spreads, right to left; in the page scroll mode only the current
// page's spread is laid out). The current page is set by the page view controller (the Tk
// viewer's rule: the page it went to, else the page under the window centre). Keys the menu cannot carry (plain letters, Home/End, arrows,
// space) are handled here, through the exported key table, while the canvas is first responder.
//
// Deep zoom (task 16.13, issue #38; progress.md Decisions 16.8): pages are laid out at the real
// zoom. A page whose image would exceed the pixel cap is tiled: its whole-page render at the
// capped (backdrop) zoom is drawn scaled up, and the 512-pixel tiles meeting the visible band
// plus a one-tile ring (safepdf_view_tiles) are rendered at the real zoom through
// safepdf_doc_render_region and drawn over it pixel for pixel, from a tile cache bounded at
// 128 MiB next to the page cache.

import AppKit
import SafePdfC

/// A `safepdf_layout`, freed when the holder goes away.
final class LayoutHolder {
    var raw: safepdf_layout

    init(_ raw: safepdf_layout) { self.raw = raw }

    deinit { safepdf_free_layout(&raw) }
}

/// A laid-out page: rectangle in scroll-region pixels, the render key and the exact view
/// parameters (for re-anchoring). A *tiled* page (task 16.13, issue #38: its image at the
/// layout's zoom exceeds the pixel cap) is laid out at the real zoom too; its whole-page render
/// (`key`) is the backdrop at the capped zoom, drawn scaled up, and its visible part is drawn
/// from tiles rendered at `tileKey`.
struct PagePlace {
    let page: Int
    let pixels: CGRect
    let key: ZoomKey?       // the whole-page render (a tiled page's backdrop); nil: not rendered
    let zoom: safepdf_rat   // pixels per page unit (the layout's zoom, never capped)
    let rotation: UInt32    // degrees: page /Rotate + user rotation
    let capped: Bool        // always false since 16.13 (safepdf_place.capped)
    let cropped: Bool
    let tiled: Bool         // View.tiled: drawn from tiles over the backdrop
    let tileKey: ZoomKey?   // a tiled page's tile render key (its zoom); nil when not tiled
    let backdropScale: CGFloat // zoom / backdrop zoom: how much the backdrop is scaled up (1: untiled)
}

/// A tile's place in the tile cache (Decisions 16.8 (b)): the page, its tile render key (zoom
/// and rotation) and the grid cell. The layers state and the rendering source are the cache
/// entry's generation.
struct TileKey: Hashable {
    let page: Int
    let key: ZoomKey
    let col: UInt32
    let row: UInt32
}

/// A cached tile: its image (w x h pixels) and rectangle in page-image pixels, the render
/// generation it was made under and when it was last wanted.
struct TileEntry {
    let image: CGImage
    let x: UInt64
    let y: UInt64
    let w: UInt64
    let h: UInt64
    let gen: Int
    var used: UInt64

    /// Bytes the image holds.
    var bytes: Int { image.bytesPerRow * image.height }
}

/// Who handles the pointer on the pages (task 11.3d1: selection, links, the cursor). Points
/// are the canvas's (view points, y down).
@MainActor protocol CanvasPointer: AnyObject {
    func pointerDown(at p: CGPoint, clicks: Int, shift: Bool)
    func pointerDragged(at p: CGPoint)
    func pointerUp(at p: CGPoint)
    /// The pointer moved (nil: it left the canvas).
    func pointerMoved(at p: CGPoint?)
}

/// A page point under a scroll-region position, in the view it was taken in (C2).
struct PageAnchor {
    let page: Int
    let q: CGPoint          // pixels from the page image's top-left
    let zoom: safepdf_rat
    let rotation: UInt32
    let backing: CGFloat
}

final class PageCanvasView: NSView {
    private(set) var document: Document?
    /// The document the pages are rendered from while saved marks are edited (task 11.3e2, the
    /// Tk viewer's `State.view`: `Save.preview`'s bytes); nil: `document` itself. Layout, text
    /// and links always come from `document`.
    private(set) var renderSource: PreviewSource?
    /// Told when the rendering source changes (task 11.3f: the thumbnails follow it).
    var onRenderSource: ((PreviewSource?) -> Void)?
    /// The handle renders go to now.
    private var renderHandle: OpaquePointer? { renderSource?.handle ?? document?.handle }
    /// Backing pixels per point to use instead of the window's (the self-test, off screen).
    var scaleOverride: CGFloat?
    private(set) var layout: LayoutHolder?
    private(set) var places: [PagePlace] = []
    private var placeOf: [Int: Int] = [:]
    private var cache: [Int: (key: ZoomKey, image: CGImage)] = [:]
    private var inflight: [Int: (key: ZoomKey, id: safepdf_request_id)] = [:]
    /// The tile cache of tiled pages (task 16.13, Decisions 16.8 (b), (f)): at most
    /// `tileCacheBytes`; tiles out of the wanted band and ring go first, then the least
    /// recently wanted.
    private var tiles: [TileKey: TileEntry] = [:]
    private var tileInflight: [TileKey: (id: safepdf_request_id, gen: Int)] = [:]
    /// The render generation of tiles: a change of the layers state or of the rendering source
    /// makes older tiles stale stand-ins (drawn until their replacement comes).
    private var tileGen = 0
    private var tileClock: UInt64 = 0
    /// The tiles wanted by the last update (current page first; per page the visible tiles,
    /// then the ring), within the cache's bound.
    private var wantedTileKeys: Set<TileKey> = []
    /// Bytes held by the tile cache (the self-test reads it).
    private(set) var tileBytes = 0
    /// The tile cache's bound: 128 MiB (Decisions 16.8 (f)), next to the page cache.
    static let tileCacheBytes = 128 << 20
    /// Per tiled page: the band (page-image pixels) and the tiles wanted for it by the last
    /// update, visible first, then the ring (the self-test reads them).
    private(set) var tileBands: [Int: safepdf_band] = [:]
    private(set) var wantedTiles: [Int: [safepdf_tile]] = [:]
    /// Tiles drawn by the last `draw(_:)`, and how many of them were drawn pixel for pixel
    /// (image size equal to the tile's, at the layout's backing scale; the self-test reads them).
    private(set) var drawnTiles = 0
    private(set) var drawnTilesExact = 0
    /// The last render error per page (the status pill shows it, task 11.3c2).
    private(set) var errors: [Int: String] = [:]
    /// The pages whose image shown was stopped by the render work allowance, with its zoom key
    /// (task 13.32; the Tk viewer's `partialKeys`): the image stays and that key is not
    /// rendered again while it is shown.
    private(set) var partialPages: [Int: ZoomKey] = [:]
    private(set) var currentPage = 0
    /// The view modes (every open starts with continuous vertical scrolling, no spreads).
    var modes = ViewModes.start
    /// The zoom drop-down's choice (Toolbar.ZoomChoice; every open starts at Automatic Zoom).
    var zoomChoice = ZoomModel.auto
    /// The user's rotation in degrees (0, 90, 180, 270), added to every page's /Rotate.
    var userRotation: UInt32 = 0
    /// The backing scale the current layout was made for.
    private(set) var laidOutBacking: CGFloat = 1
    /// The page whose size picked the current layout's zoom (the current page then).
    private(set) var laidOutPage = 0
    /// Called for every finished render (the self-test's timings).
    var onRender: ((RenderResult) -> Void)?
    /// Called when the page at the top of the view changes.
    var onCurrentPageChange: ((Int) -> Void)?
    /// Called with a page and its render error (the status pill shows it).
    var onRenderError: ((Int, String) -> Void)?
    /// Called with a page whose render the worker stopped at the render work allowance (task
    /// 13.32: the status pill says "page drawn partly: render work limit reached").
    var onRenderPartial: ((Int) -> Void)?
    /// Called when a layout cannot be computed (the window shows it as a sheet).
    var onError: ((String) -> Void)?
    /// Called just before a sharp render replaces a scaled (stale-zoom) image of a page in
    /// view: the page area cross-fades the swap.
    var onSharpSwap: (() -> Void)?
    /// Runs a command of the key table (Menu.Cmd id); returns whether it ran.
    var onKeyCommand: ((Int) -> Bool)?
    /// Scrolls by lines (arrows) or views (space) when no command takes a key: (dx, dy) in
    /// lines, or pages when `pages`.
    var onKeyScroll: ((_ dx: Int, _ dy: Int, _ pages: Bool) -> Void)?
    /// The pointer's handler (task 11.3d1).
    weak var pointer: CanvasPointer?
    /// Draws a page's overlays (search hits, the selection) above its image (task 11.3d1).
    var drawOverlay: ((Int) -> Void)?
    /// Called after every layout (task 11.3e1: the bubble and the text box are placed again).
    var onLayout: (() -> Void)?
    /// Escape on the page view (task 11.3e1, Viewer.escape); returns whether it was taken.
    var onEscape: (() -> Bool)?
    /// The context menu at a view point (task 11.3e1: the Tk viewer's mark menu).
    var contextMenu: ((CGPoint) -> NSMenu?)?
    private var tracking: NSTrackingArea?

    override var isFlipped: Bool { true }
    override var isOpaque: Bool { false }
    override var acceptsFirstResponder: Bool { document != nil }

    /// Backing pixels per point.
    var backing: CGFloat {
        scaleOverride ?? window?.backingScaleFactor ?? NSScreen.main?.backingScaleFactor ?? 1
    }

    /// The layout's scaling (screen pixels per point) as an exact rational.
    var scaling: safepdf_rat { ZoomModel.scaling(laidOutBacking) }

    /// The zoom choice's zoom for the current page (the layout's base zoom).
    var baseZoom: safepdf_rat? { layout?.raw.base_zoom }

    /// The percentage shown for the current zoom (subtitle).
    var shownPct: UInt32? {
        guard let z = baseZoom else { return nil }
        return ZoomModel.zoomPct(z, scaling: scaling)
    }

    /// Requests in flight, pages and tiles (the self-test waits for zero).
    var pendingCount: Int { inflight.count + tileInflight.count }

    /// Tile requests in flight.
    var pendingTiles: Int { tileInflight.count }

    /// The cached tile of `page` at its current tile key and grid cell (col, row), under the
    /// current layers state (nil: none yet).
    func tileImage(page: Int, col: UInt32, row: UInt32) -> CGImage? {
        guard let i = placeOf[page], let tk = places[i].tileKey,
              let e = tiles[TileKey(page: page, key: tk, col: col, row: row)], e.gen == tileGen else { return nil }
        return e.image
    }

    /// Sharp renders that replaced a scaled image (the self-test counts them).
    private(set) var sharpSwaps = 0

    /// Shows `doc` (nil: none) at Automatic Zoom without rotation (every open starts afresh,
    /// 9.r8); cancels the previous document's requests.
    func setDocument(_ doc: Document?, canvas: CGSize) {
        if let h = renderHandle {
            for (_, r) in inflight { safepdf_doc_cancel(h, r.id) }
            for (_, r) in tileInflight { safepdf_doc_cancel(h, r.id) }
        }
        renderSource = nil
        inflight.removeAll()
        cache.removeAll()
        tileInflight.removeAll()
        tiles.removeAll()
        tileBytes = 0
        wantedTileKeys = []
        tileBands = [:]
        wantedTiles = [:]
        errors.removeAll()
        partialPages.removeAll()
        document = doc
        currentPage = 0
        zoomChoice = ZoomModel.auto
        userRotation = 0
        modes = .start
        relayout(canvas: canvas)
    }

    /// Lays the pages out for a canvas of `canvas` points (the clip view's size) with the
    /// current zoom choice, rotation and backing scale.
    func relayout(canvas: CGSize) {
        guard let doc = document, doc.pageCount > 0 else {
            layout = nil
            places = []
            placeOf = [:]
            setFrameSize(canvas)
            needsDisplay = true
            onLayout?()
            return
        }
        let b = backing
        var geoms = doc.geometry
        var params = safepdf_layout_params(
            scroll: modes.scroll, spread: modes.spread,
            user_rotation: userRotation, zoom: zoomChoice,
            scaling: ZoomModel.scaling(b),
            canvas_w: UInt32(clamping: Int((canvas.width * b).rounded(.down))),
            canvas_h: UInt32(clamping: Int((canvas.height * b).rounded(.down))),
            page: min(currentPage, doc.pageCount - 1), rtl: modes.rtl)
        var out = safepdf_layout()
        guard safepdf_view_layout(&geoms, geoms.count, &params, &out) == 0 else {
            onError?("The pages could not be laid out (safepdf_view_layout failed).")
            return
        }
        let holder = LayoutHolder(out)
        // Renders take the user's rotation; the worker adds each page's /Rotate.
        let extra = (userRotation / 90) % 4
        var ps: [PagePlace] = []
        var index: [Int: Int] = [:]
        /// The render key of a zoom (nil: it does not fit the render call).
        func renderKey(_ z: safepdf_rat) -> ZoomKey? {
            guard z.num > 0, z.den > 0, let n = UInt32(exactly: z.num), let d = UInt32(exactly: z.den)
            else { return nil }
            return ZoomKey(num: n, den: d, rotation: extra)
        }
        if let raw = holder.raw.places {
            for i in 0..<holder.raw.count {
                let p = raw[i]
                // A tiled page's whole-page render is its backdrop (at most the pixel cap).
                let key = p.tiled ? renderKey(p.backdrop_zoom) : renderKey(p.zoom)
                let bz = ZoomModel.double(p.backdrop_zoom)
                let scale = p.tiled && bz > 0 ? CGFloat(ZoomModel.double(p.zoom) / bz) : 1
                index[p.page] = ps.count
                ps.append(PagePlace(page: p.page,
                                    pixels: CGRect(x: Double(p.x), y: Double(p.y), width: Double(p.w),
                                                   height: Double(p.h)),
                                    key: key, zoom: p.zoom, rotation: p.rotation,
                                    capped: p.capped, cropped: p.cropped, tiled: p.tiled,
                                    tileKey: p.tiled ? renderKey(p.zoom) : nil,
                                    backdropScale: scale.isFinite && scale > 0 ? scale : 1))
            }
        }
        layout = holder
        places = ps
        placeOf = index
        laidOutBacking = b
        laidOutPage = Int(params.page)
        setFrameSize(CGSize(width: max(canvas.width, CGFloat(holder.raw.region_w) / b),
                            height: max(canvas.height, CGFloat(holder.raw.region_h) / b)))
        needsDisplay = true
        onLayout?()
    }

    /// Makes `page` the current page (the controller's rule) and reports a change. In the page
    /// scroll mode the caller lays the pages out again when the spread changed.
    func setCurrent(_ page: Int) {
        guard let doc = document, doc.pageCount > 0 else { return }
        let p = min(max(0, page), doc.pageCount - 1)
        guard p != currentPage else { return }
        currentPage = p
        onCurrentPageChange?(p)
    }

    /// Whether the current layout shows `page` (the page scroll mode lays out one spread).
    func isLaidOut(_ page: Int) -> Bool { placeOf[page] != nil }

    /// The page at a point of the view (points): the page containing it, else the nearest one
    /// (View.pageAt).
    func page(at point: CGPoint) -> Int? {
        guard let holder = layout else { return nil }
        let b = laidOutBacking
        var hit = safepdf_page_hit()
        guard safepdf_view_page_at(&holder.raw, UInt64(max(0, point.x * b)), UInt64(max(0, point.y * b)),
                                   0, &hit) == 1 else { return nil }
        return hit.page
    }

    /// The place of a page in the current layout.
    func place(ofPage page: Int) -> PagePlace? {
        guard let i = placeOf[page] else { return nil }
        return places[i]
    }

    /// A page's rectangle in view points.
    func rect(ofPage page: Int) -> NSRect? {
        guard let i = placeOf[page] else { return nil }
        let b = laidOutBacking
        let p = places[i].pixels
        return NSRect(x: p.minX / b, y: p.minY / b, width: p.width / b, height: p.height / b)
    }

    /// The page point under `point` (view points; the page containing it, else the nearest,
    /// View.pageAt), for re-anchoring after a zoom or rotation change.
    func anchor(at point: CGPoint) -> PageAnchor? {
        guard let holder = layout else { return nil }
        let b = laidOutBacking
        var hit = safepdf_page_hit()
        guard safepdf_view_page_at(&holder.raw, UInt64(max(0, point.x * b)), UInt64(max(0, point.y * b)),
                                   0, &hit) == 1, let pl = place(ofPage: hit.page) else { return nil }
        return PageAnchor(page: hit.page,
                          q: CGPoint(x: point.x * b - pl.pixels.minX, y: point.y * b - pl.pixels.minY),
                          zoom: pl.zoom, rotation: pl.rotation, backing: b)
    }

    /// Where the anchored page point lies in the current layout (view points), by View.reanchor
    /// from the view the anchor was taken in.
    func point(of a: PageAnchor) -> CGPoint? {
        guard let doc = document, a.page < doc.geometry.count, let pl = place(ofPage: a.page),
              let q2 = ZoomModel.reanchor(z: a.zoom, rot: a.rotation, z2: pl.zoom, rot2: pl.rotation,
                                          box: doc.geometry[a.page].box, q: a.q) else { return nil }
        let b = laidOutBacking
        return CGPoint(x: (pl.pixels.minX + q2.x) / b, y: (pl.pixels.minY + q2.y) / b)
    }

    /// The scroll position (points, top of the visible area) that shows `page` from its top
    /// (View.topFor through safepdf_view_page_at).
    func scrollTop(forPage page: Int, viewHeight: CGFloat) -> CGFloat? {
        hitOf(page, viewHeight: viewHeight).map { CGFloat($0.top) / laidOutBacking }
    }

    /// The scroll position that shows `page` down to its bottom (View.bottomFor).
    func scrollBottom(forPage page: Int, viewHeight: CGFloat) -> CGFloat? {
        hitOf(page, viewHeight: viewHeight).map { CGFloat($0.bottom) / laidOutBacking }
    }

    private func hitOf(_ page: Int, viewHeight: CGFloat) -> safepdf_page_hit? {
        guard let holder = layout, let i = placeOf[page] else { return nil }
        let b = laidOutBacking
        let p = places[i].pixels
        var hit = safepdf_page_hit()
        guard safepdf_view_page_at(&holder.raw, UInt64(p.midX), UInt64(p.minY),
                                   UInt64(max(0, viewHeight * b)), &hit) == 1 else { return nil }
        return hit
    }

    /// Requests renders for the pages meeting `visible` (plus one each side, View.wantedPages),
    /// cancels requests for pages no longer wanted and drops far-away images. The current page
    /// is rendered first. Tiled pages also get their tiles for `visible` (`updateTiles`).
    func updateRenders(visible: NSRect) {
        guard let doc = document, let holder = layout else { return }
        let b = laidOutBacking
        let top = UInt64(max(0, visible.minY * b))
        let bottom = UInt64(max(0, visible.maxY * b))
        var band = safepdf_page_band()
        guard safepdf_view_pages_in_band(&holder.raw, top, bottom, &band) == 0 else { return }
        var wanted: [Int] = []
        if let w = band.wanted { for i in 0..<band.wanted_count { wanted.append(w[i]) } }
        var shown: [Int] = []
        if let v = band.visible { for i in 0..<band.visible_count { shown.append(v[i]) } }
        safepdf_free_page_band(&band)

        let wantedSet = Set(wanted)
        let h = renderHandle ?? doc.handle
        for (page, r) in inflight where !wantedSet.contains(page) {
            safepdf_doc_cancel(h, r.id)
            inflight[page] = nil
        }
        if let lo = wanted.min(), let hi = wanted.max() {
            for page in cache.keys where page < lo - 2 || page > hi + 2 {
                cache[page] = nil
                partialPages[page] = nil
            }
            for (k, e) in tiles where k.page < lo - 2 || k.page > hi + 2 {
                tiles[k] = nil
                tileBytes -= e.bytes
            }
        }
        // The current page first, then the tiles in view, then the other pages (Decisions 16.8 (b)).
        for page in wanted where page == currentPage {
            request(page, doc: doc, priority: Int32(SAFEPDF_PRIO_CURRENT))
        }
        updateTiles(visible: visible, pages: shown, doc: doc)
        for page in wanted where page != currentPage {
            request(page, doc: doc, priority: Int32(SAFEPDF_PRIO_VISIBLE))
        }
    }

    // MARK: tiles (task 16.13, issue #38; Decisions 16.8 (b), (c), (f))

    /// Pixels of a point coordinate at the layout's backing scale, rounded down (`up`: up), as a
    /// signed 64-bit value (clamped: Swift's Int64(Double) traps on huge or non-finite values).
    private func devicePixels(_ v: CGFloat, up: Bool = false) -> Int64 {
        let p = (v * laidOutBacking).rounded(up ? .up : .down)
        guard p.isFinite else { return 0 }
        return Int64(max(-9e15, min(9e15, p)))
    }

    /// Requests the tiles of the tiled pages among `pages` (the pages meeting `visible`) for the
    /// band `visible` covers plus a one-tile ring (View.tilesFor through safepdf_view_tiles):
    /// the current page first, each page's visible tiles before its ring, at most
    /// `tileCacheBytes` of them (the ring is dropped first). Requests no longer wanted are
    /// cancelled. During a live pinch nothing changes: the canvas is scaled as it is, and the
    /// tiles for the zoom the pinch ends at are asked for after its commit.
    ///
    /// Every tile goes at the visible priority, in that order (the worker answers equal
    /// priorities oldest first): the worker kills a priority-0 request in flight for 250 ms
    /// when a priority-0 one 100 ms newer comes (Worker.Client, "the user moved on"), so tiles
    /// revealed at priority 0 while the user scrolls would keep killing a slow page's
    /// preparation. The current page's whole-page render (priority 0) still comes first.
    private func updateTiles(visible: NSRect, pages: [Int], doc: Document) {
        if let sv = enclosingScrollView, sv.magnification != 1 { return }
        let h = renderHandle ?? doc.handle
        let side = ZoomModel.tileSide
        let x0 = devicePixels(visible.minX), y0 = devicePixels(visible.minY)
        let x1 = devicePixels(visible.maxX, up: true), y1 = devicePixels(visible.maxY, up: true)
        var visibleTiles: [(TileKey, safepdf_tile)] = []
        var ringTiles: [(TileKey, safepdf_tile)] = []
        var bands: [Int: safepdf_band] = [:]
        var lists: [Int: [safepdf_tile]] = [:]
        let order = pages.filter { $0 == currentPage } + pages.filter { $0 != currentPage }
        for page in order {
            guard let i = placeOf[page], places[i].tiled, let tk = places[i].tileKey else { continue }
            let pl = places[i]
            // The visible part in page-image pixels (View.pageBand): viewport less the place.
            let band = safepdf_band(x: x0 - Int64(pl.pixels.minX), y: y0 - Int64(pl.pixels.minY),
                                    w: max(0, x1 - x0), h: max(0, y1 - y0))
            guard let ts = ZoomModel.tiles(width: UInt64(pl.pixels.width), height: UInt64(pl.pixels.height),
                                           band: band, side: side, ring: 1) else { continue }
            bands[page] = band
            for t in ts {
                let key = TileKey(page: page, key: tk, col: t.col, row: t.row)
                let seen = Int64(t.x) < band.x + band.w && Int64(t.x + t.w) > band.x &&
                    Int64(t.y) < band.y + band.h && Int64(t.y + t.h) > band.y
                if seen { visibleTiles.append((key, t)) } else { ringTiles.append((key, t)) }
            }
        }
        // Within the cache's bound (4 bytes a pixel), the ring dropped first.
        var want: [(TileKey, safepdf_tile)] = []
        var bytes = 0
        for item in visibleTiles + ringTiles {
            let b = 4 * Int(item.1.w) * Int(item.1.h)
            if bytes + b > Self.tileCacheBytes { continue }
            bytes += b
            want.append(item)
            lists[item.0.page, default: []].append(item.1)
        }
        wantedTileKeys = Set(want.map { $0.0 })
        tileBands = bands
        wantedTiles = lists
        for (k, r) in tileInflight where !wantedTileKeys.contains(k) || r.gen != tileGen {
            safepdf_doc_cancel(h, r.id)
            tileInflight[k] = nil
        }
        tileClock += 1
        let gen = tileGen
        let prio = Int32(SAFEPDF_PRIO_VISIBLE)
        for (k, t) in want {
            if let e = tiles[k] {
                tiles[k]?.used = tileClock
                if e.gen == gen { continue }
            }
            if tileInflight[k] != nil { continue }
            let x = t.x, y = t.y, w = t.w, hh = t.h
            let id = Rendering.submitRegion(handle: h, layers: doc.layers, page: k.page, key: k.key,
                                            x: x, y: y, w: w, h: hh, priority: prio) { [weak self] res in
                self?.tileDone(k, x: x, y: y, w: w, h: hh, gen: gen, res)
            }
            if id != 0 { tileInflight[k] = (id, gen) }
        }
    }

    /// A tile render came back: kept when it is of the current generation (replacing a stale
    /// stand-in of its cell), the cache trimmed to its bound, the tile's rectangle redrawn — a
    /// tile in view cross-fades over the scaled backdrop under it.
    private func tileDone(_ k: TileKey, x: UInt64, y: UInt64, w: UInt64, h: UInt64, gen: Int,
                          _ res: RenderResult) {
        if tileInflight[k]?.id == res.id { tileInflight[k] = nil }
        if let image = res.image {
            guard gen == tileGen else { return }
            if let old = tiles[k] { tileBytes -= old.bytes }
            let e = TileEntry(image: image, x: x, y: y, w: w, h: h, gen: gen, used: tileClock)
            tiles[k] = e
            tileBytes += e.bytes
            trimTiles()
            guard let i = placeOf[k.page], places[i].tileKey == k.key, tiles[k] != nil else { return }
            errors[k.page] = nil
            let r = tileRect(places[i], x: x, y: y, w: w, h: h)
            if r.intersects(visibleRect) {
                sharpSwaps += 1
                onSharpSwap?()
            }
            setNeedsDisplay(r)
        } else if let e = res.error {
            errors[k.page] = e
            NSLog("SafePDF: page %d, tile %u,%u: %@", k.page + 1, k.col, k.row, e)
            onRenderError?(k.page, e)
        }
    }

    /// Drops tiles until the cache holds at most `tileCacheBytes`: first those not wanted (or
    /// stale), then the least recently wanted.
    private func trimTiles() {
        guard tileBytes > Self.tileCacheBytes else { return }
        let gen = tileGen
        let order = tiles.sorted { a, b in
            let wa = a.value.gen == gen && wantedTileKeys.contains(a.key)
            let wb = b.value.gen == gen && wantedTileKeys.contains(b.key)
            if wa != wb { return !wa }
            return a.value.used < b.value.used
        }
        for (k, e) in order {
            if tileBytes <= Self.tileCacheBytes { break }
            tiles[k] = nil
            tileBytes -= e.bytes
        }
    }

    /// A tile's rectangle in view points.
    private func tileRect(_ place: PagePlace, x: UInt64, y: UInt64, w: UInt64, h: UInt64) -> NSRect {
        let b = laidOutBacking
        return NSRect(x: (place.pixels.minX + CGFloat(x)) / b, y: (place.pixels.minY + CGFloat(y)) / b,
                      width: CGFloat(w) / b, height: CGFloat(h) / b)
    }

    /// Draws the cached tiles of a tiled page at its tile key over its backdrop, each pixel for
    /// pixel into its rectangle (a stale tile, of an older layers state or rendering source,
    /// stands in until its replacement comes).
    private func drawTiles(_ place: PagePlace, page r: NSRect, dirty: NSRect, in cg: CGContext) {
        guard let tk = place.tileKey else { return }
        let b = laidOutBacking
        cg.saveGState()
        cg.clip(to: r)
        for (k, e) in tiles where k.page == place.page && k.key == tk {
            let tr = tileRect(place, x: e.x, y: e.y, w: e.w, h: e.h)
            guard tr.intersects(dirty) else { continue }
            cg.saveGState()
            cg.translateBy(x: tr.minX, y: tr.maxY)
            cg.scaleBy(x: 1, y: -1)
            cg.draw(e.image, in: CGRect(origin: .zero, size: tr.size))
            cg.restoreGState()
            drawnTiles += 1
            if e.image.width == Int(e.w) && e.image.height == Int(e.h) && b == backing { drawnTilesExact += 1 }
        }
        cg.restoreGState()
    }

    private func request(_ page: Int, doc: Document, priority: Int32) {
        guard let i = placeOf[page], let key = places[i].key else { return }
        if cache[page]?.key == key { return }
        let h = renderHandle ?? doc.handle
        if let r = inflight[page] {
            if r.key == key { return }
            safepdf_doc_cancel(h, r.id)
            inflight[page] = nil
        }
        let id = Rendering.submit(handle: h, layers: doc.layers, page: page, key: key,
                                  priority: priority) { [weak self] res in
            self?.renderDone(res)
        }
        if id != 0 { inflight[page] = (key, id) }
    }

    private func renderDone(_ res: RenderResult) {
        if inflight[res.page]?.id == res.id { inflight[res.page] = nil }
        if let image = res.image, let i = placeOf[res.page] {
            // Keep it when it is for the current zoom, or nothing better is there yet.
            let current = places[i].key == res.key
            if current || cache[res.page] == nil {
                let replacesScaled = current && cache[res.page].map { $0.key != res.key } == true
                if replacesScaled, let r = rect(ofPage: res.page), r.intersects(visibleRect) {
                    sharpSwaps += 1
                    onSharpSwap?()
                }
                cache[res.page] = (res.key, image)
                errors[res.page] = nil
                partialPages[res.page] = res.partial ? res.key : nil
                if let r = rect(ofPage: res.page) { setNeedsDisplay(r) }
                if res.partial { onRenderPartial?(res.page) }
            }
        } else if let e = res.error {
            errors[res.page] = e
            NSLog("SafePDF: page %d: %@", res.page + 1, e)
            onRenderError?(res.page, e)
        }
        onRender?(res)
    }

    /// The document's layers state changed (task 11.3d2, the layers panel; Viewer.applyLayers):
    /// running renders are stale and cancelled; the images shown stay, drawn as scaled stand-ins
    /// (their key no longer matches), until the renders under the new state replace them
    /// (cross-faded). Tiles likewise: those cached become stale stand-ins (a new generation)
    /// until their re-renders replace them. Returns the number of renders requested again
    /// (pages and tiles).
    @discardableResult
    func layersChanged() -> Int {
        guard document != nil, let h = renderHandle else { return 0 }
        for (_, r) in inflight { safepdf_doc_cancel(h, r.id) }
        inflight.removeAll()
        for (_, r) in tileInflight { safepdf_doc_cancel(h, r.id) }
        tileInflight.removeAll()
        tileGen += 1
        for (page, entry) in cache {
            cache[page] = (ZoomKey(num: 0, den: 1, rotation: entry.key.rotation), entry.image)
        }
        errors.removeAll()
        partialPages.removeAll()
        updateRenders(visible: visibleRect)
        return inflight.count + tileInflight.count
    }

    /// The pages are rendered from `source` from now on (task 11.3e2, Viewer.updatePreview: a
    /// new preview of edited saved marks, or nil for the document itself): running renders are
    /// cancelled; the images shown stay as scaled stand-ins until the new renders replace them
    /// (cross-faded), as after a change of the layers. Returns the renders requested again.
    @discardableResult
    func setRenderSource(_ source: PreviewSource?) -> Int {
        guard document != nil else { return 0 }
        if source === renderSource { return 0 }
        if let h = renderHandle {
            for (_, r) in inflight { safepdf_doc_cancel(h, r.id) }
            for (_, r) in tileInflight { safepdf_doc_cancel(h, r.id) }
        }
        tileInflight.removeAll()
        renderSource = source
        onRenderSource?(source)
        return layersChanged()
    }

    override func draw(_ dirtyRect: NSRect) {
        guard let cg = NSGraphicsContext.current?.cgContext else { return }
        cg.interpolationQuality = .high
        let b = laidOutBacking
        drawnTiles = 0
        drawnTilesExact = 0
        // Per page, bottom to top: the white paper, the page image (a tiled page's backdrop,
        // scaled up), the tiles of a tiled page, the overlays, the frame.
        for place in places {
            guard let r = rect(ofPage: place.page), r.intersects(dirtyRect) else { continue }
            // The paper stays white in dark mode (docs/macos-design.md §2).
            NSColor.white.setFill()
            r.fill()
            // An image of another zoom is drawn scaled into the page until the sharp one comes
            // (then it cross-fades); one of another rotation would be drawn distorted: skipped.
            if let entry = cache[place.page], entry.key.rotation == place.key?.rotation {
                var target = r
                if entry.key == place.key {
                    // At the current zoom the image is drawn pixel for pixel (a cropped page's
                    // image is smaller than its place); a tiled page's backdrop is scaled up by
                    // zoom / backdrop zoom from the page's top-left, as the tiles are placed
                    // (PDF.js's detail view: no white while tiles come, Decisions 16.8 (c)).
                    let s = place.tiled ? place.backdropScale : 1
                    target.size = CGSize(width: CGFloat(entry.image.width) * s / b,
                                         height: CGFloat(entry.image.height) * s / b)
                }
                cg.saveGState()
                cg.clip(to: r)
                cg.translateBy(x: target.minX, y: target.maxY)
                cg.scaleBy(x: 1, y: -1)
                cg.draw(entry.image, in: CGRect(origin: .zero, size: target.size))
                cg.restoreGState()
            }
            if place.tiled { drawTiles(place, page: r, dirty: dirtyRect, in: cg) }
            drawOverlay?(place.page)
            NSColor.separatorColor.setStroke()
            let frame = NSBezierPath(rect: r.insetBy(dx: -0.5, dy: -0.5))
            frame.lineWidth = 1
            frame.stroke()
        }
    }

    // MARK: keys (the key table's bindings that are not menu key equivalents)

    override func mouseDown(with event: NSEvent) {
        window?.makeFirstResponder(self)
        guard let p = pointer, document != nil else {
            super.mouseDown(with: event)
            return
        }
        p.pointerDown(at: convert(event.locationInWindow, from: nil), clicks: event.clickCount,
                      shift: event.modifierFlags.contains(.shift))
    }

    override func mouseDragged(with event: NSEvent) {
        guard let p = pointer, document != nil else { return super.mouseDragged(with: event) }
        p.pointerDragged(at: convert(event.locationInWindow, from: nil))
        autoscroll(with: event) // a drag past the visible area scrolls it
    }

    override func mouseUp(with event: NSEvent) {
        guard let p = pointer, document != nil else { return super.mouseUp(with: event) }
        p.pointerUp(at: convert(event.locationInWindow, from: nil))
    }

    override func mouseMoved(with event: NSEvent) {
        pointer?.pointerMoved(at: convert(event.locationInWindow, from: nil))
    }

    override func mouseExited(with event: NSEvent) {
        pointer?.pointerMoved(at: nil)
    }

    override func cursorUpdate(with event: NSEvent) {
        guard let p = pointer, document != nil else { return super.cursorUpdate(with: event) }
        p.pointerMoved(at: convert(event.locationInWindow, from: nil))
    }

    /// The pointer is tracked over the visible area (moves set the cursor, Toolbar.cursorFor).
    override func updateTrackingAreas() {
        super.updateTrackingAreas()
        if let t = tracking { removeTrackingArea(t) }
        let t = NSTrackingArea(rect: .zero, options: [.mouseMoved, .mouseEnteredAndExited, .cursorUpdate,
                                                      .activeInKeyWindow, .inVisibleRect],
                               owner: self, userInfo: nil)
        addTrackingArea(t)
        tracking = t
    }

    override func menu(for event: NSEvent) -> NSMenu? {
        guard document != nil, let make = contextMenu else { return super.menu(for: event) }
        return make(convert(event.locationInWindow, from: nil))
    }

    override func keyDown(with event: NSEvent) {
        if event.charactersIgnoringModifiers == "\u{1b}",
           event.modifierFlags.intersection([.command, .shift, .option, .control]).isEmpty,
           onEscape?() == true {
            return
        }
        if document != nil, let cmd = PageKeys.shared.command(for: event), onKeyCommand?(cmd) == true {
            return
        }
        if document != nil, let (dx, dy, pages) = PageKeys.scroll(for: event), let scroll = onKeyScroll {
            scroll(dx, dy, pages)
            return
        }
        super.keyDown(with: event)
    }
}

/// The page view's keys: the bindings of the exported key table (Menu.keyTable .aqua) that
/// KeyEquivalents keeps out of the menubar (no Command or Control: they would be taken from
/// text fields), plus the scrolling keys of the Tk viewer's canvas (arrows by lines, space and
/// shift-space by views).
@MainActor final class PageKeys {
    static let shared = PageKeys()

    private struct Binding {
        let character: String      // what KeyEquivalents matches (lower case for letters)
        let flags: NSEvent.ModifierFlags
        let letter: Bool
        let command: Int
    }

    private let bindings: [Binding]

    private init() {
        var bs: [Binding] = []
        for b in Chrome.keys() ?? [] where !b.isAction && !KeyEquivalents.usableInMenu(b.key) {
            guard let (eq, flags) = KeyEquivalents.translate(b.key) else { continue }
            let letter = eq.count == 1 && eq.unicodeScalars.allSatisfy { CharacterSet.letters.contains($0) }
            bs.append(Binding(character: eq, flags: flags, letter: letter, command: b.target))
        }
        bindings = bs
    }

    /// The keys handled here, as "mods:character" (the self-test lists them).
    var described: [String] { bindings.map { "\($0.flags.rawValue):\($0.character)->\($0.command)" } }

    private static let mask: NSEvent.ModifierFlags = [.command, .shift, .option, .control]

    /// The command a key event runs, if any. A letter matches with its Shift state; for other
    /// characters Shift is part of the character ("+" is Shift-= on many layouts) and ignored.
    func command(for event: NSEvent) -> Int? {
        guard event.type == .keyDown, let chars = event.charactersIgnoringModifiers, !chars.isEmpty
        else { return nil }
        let flags = event.modifierFlags.intersection(Self.mask)
        let lower = chars.lowercased()
        for b in bindings where b.character == lower || b.character == chars {
            if b.letter {
                if flags == b.flags { return b.command }
            } else if flags.subtracting(.shift) == b.flags.subtracting(.shift) {
                return b.command
            }
        }
        return nil
    }

    /// Arrow keys (one line), space and shift-space (one view) without other modifiers.
    static func scroll(for event: NSEvent) -> (Int, Int, Bool)? {
        guard event.type == .keyDown, let chars = event.charactersIgnoringModifiers,
              let u = chars.unicodeScalars.first else { return nil }
        let flags = event.modifierFlags.intersection(mask)
        switch Int(u.value) {
        case NSUpArrowFunctionKey where flags.isEmpty: return (0, -1, false)
        case NSDownArrowFunctionKey where flags.isEmpty: return (0, 1, false)
        case NSLeftArrowFunctionKey where flags.isEmpty: return (-1, 0, false)
        case NSRightArrowFunctionKey where flags.isEmpty: return (1, 0, false)
        case 0x20 where flags.isEmpty: return (0, 1, true)
        case 0x20 where flags == .shift: return (0, -1, true)
        default: return nil
        }
    }
}
