// Rendering.swift — asynchronous page renders through safepdf_doc_render (task 11.3b) and tile
// renders through safepdf_doc_render_region (task 16.13, issue #38).
// Plan.md §6 Phase 11; docs/macos-design.md §3 decisions 3 and 4 (pixels: one memcpy in the
// shim, then zero-copy into a CGImage; completion callbacks on the main queue). Task 13.32: a
// page the worker stopped at the render work allowance arrives as an image with `partial` set.

import CoreGraphics
import Foundation
import SafePdfC

/// A finished render.
struct RenderResult {
    let id: safepdf_request_id
    let page: Int
    let key: ZoomKey
    let image: CGImage?
    let error: String?
    let cancelled: Bool
    let ms: Double
    /// The worker stopped the page at the render work allowance (task 13.32,
    /// `safepdf_image.partial`): `image` holds the pixels painted until then.
    let partial: Bool
}

/// The exact render zoom of a request (pixels per point as a rational, as passed to the core).
struct ZoomKey: Hashable {
    let num: UInt32
    let den: UInt32
    let rotation: UInt32
}

/// The context of one request: who gets the result. Retained across the C call and released
/// exactly once by the callback (the C API calls back exactly once per submitted request).
@MainActor final class RenderTicket {
    let page: Int
    let key: ZoomKey
    let started: Double
    let deliver: @MainActor (RenderResult) -> Void

    init(page: Int, key: ZoomKey, deliver: @escaping @MainActor (RenderResult) -> Void) {
        self.page = page
        self.key = key
        self.started = Core.nowMs()
        self.deliver = deliver
    }
}

enum Rendering {
    /// Submits a render of `page` at `key` with `priority`; the result arrives on the main
    /// queue. Returns the request id (0: not submitted, `deliver` is never called).
    @MainActor static func submit(_ doc: Document, page: Int, key: ZoomKey, priority: Int32,
                                  deliver: @escaping @MainActor (RenderResult) -> Void) -> safepdf_request_id {
        submit(handle: doc.handle, layers: doc.layers, page: page, key: key, priority: priority,
               deliver: deliver)
    }

    /// Submits a render to the document `handle` (a `Document`'s, or the preview of edited saved
    /// marks, task 11.3e2) under `layers` (task 11.3d2; nil: the default state).
    @MainActor static func submit(handle: OpaquePointer, layers: LayersState?, page: Int, key: ZoomKey,
                                  priority: Int32,
                                  deliver: @escaping @MainActor (RenderResult) -> Void) -> safepdf_request_id {
        let ticket = RenderTicket(page: page, key: key, deliver: deliver)
        let ctx = Unmanaged.passRetained(ticket).toOpaque()
        let id: safepdf_request_id
        if let layers {
            id = layers.withC { st in
                safepdf_doc_render(handle, page, key.num, key.den, key.rotation, st, priority,
                                   DispatchQueue.main, renderCallback, ctx)
            }
        } else {
            id = safepdf_doc_render(handle, page, key.num, key.den, key.rotation, nil, priority,
                                    DispatchQueue.main, renderCallback, ctx)
        }
        if id == 0 { Unmanaged<RenderTicket>.fromOpaque(ctx).release() }
        return id
    }

    /// Submits a render of the window (`x`, `y`, `w`, `h`) of `page` at `key` (task 16.13, issue
    /// #38: one tile of a tiled page, through safepdf_doc_render_region): the coordinates are
    /// page-image pixels at the key's zoom and rotation, as safepdf_view_tiles gives them; the
    /// image delivered is exactly w x h pixels. Same callback, priorities, cancel and deadline
    /// as `submit`; the result's `page` and `key` are the tile's. Returns the request id (0: not
    /// submitted, `deliver` is never called).
    @MainActor static func submitRegion(handle: OpaquePointer, layers: LayersState?, page: Int, key: ZoomKey,
                                        x: UInt64, y: UInt64, w: UInt64, h: UInt64, priority: Int32,
                                        deliver: @escaping @MainActor (RenderResult) -> Void) -> safepdf_request_id {
        let ticket = RenderTicket(page: page, key: key, deliver: deliver)
        let ctx = Unmanaged.passRetained(ticket).toOpaque()
        let id: safepdf_request_id
        if let layers {
            id = layers.withC { st in
                safepdf_doc_render_region(handle, page, key.num, key.den, key.rotation, x, y, w, h, st,
                                          priority, DispatchQueue.main, renderCallback, ctx)
            }
        } else {
            id = safepdf_doc_render_region(handle, page, key.num, key.den, key.rotation, x, y, w, h, nil,
                                           priority, DispatchQueue.main, renderCallback, ctx)
        }
        if id == 0 { Unmanaged<RenderTicket>.fromOpaque(ctx).release() }
        return id
    }

    /// The C callback: runs on the main queue (the queue passed above).
    private static let renderCallback: safepdf_render_fn = { context, requestId, status, error, image in
        guard let context else {
            safepdf_free_image(image)
            return
        }
        let errorText = error.map { String(cString: $0) }
        // The pointers cross into the main-actor closure as integers: this callback already
        // runs on the main queue, and the ticket and image are owned by this call alone.
        let contextBits = UInt(bitPattern: context)
        let imageBits = UInt(bitPattern: image)
        MainActor.assumeIsolated {
            guard let ctx = UnsafeMutableRawPointer(bitPattern: contextBits) else { return }
            let ticket = Unmanaged<RenderTicket>.fromOpaque(ctx).takeRetainedValue()
            let image = UnsafeMutablePointer<safepdf_image>(bitPattern: imageBits)
            var cg: CGImage? = nil
            var partial = false
            if status == SAFEPDF_STATUS_OK, let image {
                partial = image.pointee.partial
                cg = cgImage(taking: image)
            } else {
                safepdf_free_image(image)
            }
            ticket.deliver(RenderResult(id: requestId, page: ticket.page, key: ticket.key, image: cg,
                                        error: status == SAFEPDF_STATUS_ERROR ? (errorText ?? "render failed") : nil,
                                        cancelled: status == SAFEPDF_STATUS_CANCELLED,
                                        ms: Core.nowMs() - ticket.started, partial: partial))
        }
    }

    /// Wraps a rendered image without copying: the CGDataProvider owns the C struct and frees
    /// it with safepdf_free_image when the image is gone.
    static func cgImage(taking img: UnsafeMutablePointer<safepdf_image>) -> CGImage? {
        let w = img.pointee.width, h = img.pointee.height, stride = img.pointee.stride
        guard let data = img.pointee.rgba, w > 0, h > 0, stride >= 4 * w,
              let space = CGColorSpace(name: CGColorSpace.sRGB) else {
            safepdf_free_image(img)
            return nil
        }
        guard let provider = CGDataProvider(
            dataInfo: UnsafeMutableRawPointer(img), data: data, size: stride * h,
            releaseData: { info, _, _ in
                if let info { safepdf_free_image(info.assumingMemoryBound(to: safepdf_image.self)) }
            })
        else {
            safepdf_free_image(img)
            return nil
        }
        return CGImage(width: w, height: h, bitsPerComponent: 8, bitsPerPixel: 32, bytesPerRow: stride,
                       space: space, bitmapInfo: CGBitmapInfo(rawValue: CGImageAlphaInfo.noneSkipLast.rawValue),
                       provider: provider, decode: nil, shouldInterpolate: true, intent: .defaultIntent)
    }
}
