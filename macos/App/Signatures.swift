// Signatures.swift — the signature badge, the details panel and the trust anchors (task 14.10b).
// Plan.md §6 Phase 14 (task 14.10: a titlebar badge and a details panel, in both shells);
// docs/signatures.md (the trust model: anchors are data the user supplies, no bundled list, no
// system store; "not verified"; revocation is never checked; the signing time is the signer's
// claim). Unverified shell code: every text shown here comes from the core through
// safepdf_doc_verify_sigs (SafePdf/Shell/Ffi/Sigs.lean makes it from the worker's verdicts, so
// the words are the Tk viewer's); this file only lays the strings out.
//
// * TrustAnchors: the certificate files or folders the user chose (File → Trust Anchors…, an
//   NSOpenPanel; DER or PEM, the PEM split into certificates in pure Lean). Task 14.22b: a
//   folder is remembered across launches (its path in the defaults; the app is not sandboxed,
//   so no security-scoped bookmark) and read again at launch and at every document open; files
//   stay for the session only. The folder's filter and order and the bounded set are the 14.22a
//   rules, decided in Lean (safepdf_anchor_names, safepdf_anchor_set_*). Each read (and each
//   folder listing) is recorded in the Files Touched log.
// * SigVerify: the C call and its callback (as Rendering's); the time is `Date()`, passed as data.
// * SigBadge: the titlebar accessory (valid / changed after signing / unsupported / signer not
//   trusted / not verified / invalid — the classes and ranking both shells share; none for a document without signature fields; "checking
//   signatures…" while the worker runs).
// * SignaturesWindow: the details (per signature: field, signer, the claimed signing time marked
//   unverified, coverage with trailer changes and undisplayed bytes, every check, the chain path,
//   "revocation not checked").

import AppKit
import SafePdfC

/// One detail line of a signature (label and value, from the core).
struct SigLine: Sendable {
    let label: String
    let value: String
}

/// One signature field's verdict as shown (copied out of `safepdf_sig`).
struct SigEntry: Sendable {
    /// The class (SAFEPDF_SIG_BADGE_*).
    let badge: Int
    /// The page of its widget (0-based), when known.
    let page: Int?
    let field: String
    let signer: String
    let summary: String
    let headline: String
    /// The signer's claimed signing time ("" when none; not verified).
    let signingTime: String
    let lines: [SigLine]
}

/// What a verification gave (copied out of `safepdf_sig_list`, or made here for an internal
/// error, which is shown as "not verified").
struct SigReport: Sendable {
    /// SAFEPDF_SIGS_*.
    let state: Int
    /// The document's badge (SAFEPDF_SIG_BADGE_*).
    let badge: Int
    let badgeText: String
    /// Why there is no verdict ("" with verdicts).
    let why: String
    /// The badge's tooltip.
    let detail: String
    /// Signature fields in the document (`entries` may hold fewer: the C API's cap).
    let total: Int
    let entries: [SigEntry]

    static let badgeNone = Int(SAFEPDF_SIG_BADGE_NONE.rawValue)
    static let badgeValid = Int(SAFEPDF_SIG_BADGE_VALID.rawValue)
    static let badgeChanged = Int(SAFEPDF_SIG_BADGE_CHANGED.rawValue)
    static let badgeUnsupported = Int(SAFEPDF_SIG_BADGE_UNSUPPORTED.rawValue)
    static let badgeNotTrusted = Int(SAFEPDF_SIG_BADGE_NOT_TRUSTED.rawValue)
    static let badgeNotVerified = Int(SAFEPDF_SIG_BADGE_NOT_VERIFIED.rawValue)
    static let badgeInvalid = Int(SAFEPDF_SIG_BADGE_INVALID.rawValue)
    static let stateVerdicts = Int(SAFEPDF_SIGS_VERDICTS.rawValue)

    /// Copies `list` (the caller frees it).
    init(_ list: UnsafeMutablePointer<safepdf_sig_list>) {
        let x = list.pointee
        state = Int(x.state.rawValue)
        badge = Int(x.badge.rawValue)
        badgeText = Core.string(x.badge_text)
        why = Core.string(x.why)
        detail = Core.string(x.detail)
        var es: [SigEntry] = []
        if let sigs = x.sigs {
            for i in 0..<x.count {
                let g = sigs[i]
                var ls: [SigLine] = []
                if let lp = g.lines {
                    for k in 0..<g.line_count {
                        ls.append(SigLine(label: Core.string(lp[k].label), value: Core.string(lp[k].value)))
                    }
                }
                es.append(SigEntry(badge: Int(g.badge.rawValue), page: g.has_page != 0 ? Int(g.page) : nil,
                                   field: Core.string(g.field), signer: Core.string(g.signer),
                                   summary: Core.string(g.summary), headline: Core.string(g.headline),
                                   signingTime: Core.string(g.signing_time), lines: ls))
            }
        }
        entries = es
        total = max(Int(x.total), es.count)
    }

    /// No verdict because of `error` (an internal error of the C API, or a verification that
    /// could not start): "not verified (error)", as the core words a failed request.
    init(error: String) {
        state = Int(SAFEPDF_SIGS_FAILED.rawValue)
        badge = Self.badgeNotVerified
        badgeText = "signatures not verified"
        why = error
        detail = "not verified (\(error))"
        total = 0
        entries = []
    }

    /// The details panel's text: what was checked against what, then one block per signature.
    func text(document: String, anchors: [String], checkedAt: Date) -> String {
        var out: [String] = ["Signatures of \(document)"]
        if badge == Self.badgeNone {
            out.append("The document has no signature fields.")
        } else {
            out.append(badgeText)
        }
        if state != Self.stateVerdicts { out.append(detail) }
        let f = ISO8601DateFormatter()
        out.append(contentsOf: anchors)
        out.append("Checked at \(f.string(from: checkedAt)) (this computer's clock). Revocation is never checked; "
            + "signing times are the signer's claims, not verified.")
        for (i, e) in entries.enumerated() {
            out.append("")
            let page = e.page.map { " (page \($0 + 1))" } ?? ""
            out.append("Signature \(i + 1) of \(total): \(e.field)\(page)")
            out.append("  \(e.headline)")
            for l in e.lines { out.append("  \(l.label): \(l.value)") }
        }
        if total > entries.count {
            out.append("")
            out.append("\(total - entries.count) more signature(s) not shown (the details list is capped).")
        }
        return out.joined(separator: "\n")
    }
}

/// The C call (as `Rendering`): the outcome arrives on the main queue.
enum SigVerify {
    /// Verifies the signatures of the document `handle` with the anchor files' bytes `anchors`
    /// at `now`; `deliver` gets the report, or nil when the document was closed (cancelled).
    /// Returns the request id (0: not submitted, `deliver` is never called).
    @MainActor static func submit(handle: OpaquePointer, anchors: [Data], now: Date,
                                  deliver: @escaping @MainActor (SigReport?) -> Void) -> safepdf_request_id {
        let ticket = SigsTicket(deliver: deliver)
        let ctx = Unmanaged.passRetained(ticket).toOpaque()
        // Copies of the anchors that live for the call (the C API copies them before it returns).
        var bufs: [UnsafeMutablePointer<UInt8>] = []
        var items: [safepdf_bytes] = []
        for d in anchors {
            let p = UnsafeMutablePointer<UInt8>.allocate(capacity: max(d.count, 1))
            d.copyBytes(to: p, count: d.count)
            bufs.append(p)
            items.append(safepdf_bytes(data: p, len: d.count))
        }
        defer { for p in bufs { p.deallocate() } }
        let secs = now.timeIntervalSince1970.rounded(.down)
        let t: Int64 = secs.isFinite ? Int64(min(max(secs, -9.0e18), 9.0e18)) : 0
        let id = items.withUnsafeBufferPointer { buf in
            safepdf_doc_verify_sigs(handle, buf.baseAddress, buf.count, t, DispatchQueue.main, sigsCallback, ctx)
        }
        if id == 0 { Unmanaged<SigsTicket>.fromOpaque(ctx).release() }
        return id
    }

    /// The C callback: runs on the main queue (the queue passed above).
    private static let sigsCallback: safepdf_sigs_fn = { context, _, status, error, list in
        guard let context else {
            safepdf_free_sigs(list)
            return
        }
        let errorText = error.map { String(cString: $0) }
        // The pointers cross into the main-actor closure as integers: this callback already
        // runs on the main queue, and the ticket and the list are owned by this call alone.
        let contextBits = UInt(bitPattern: context)
        let listBits = UInt(bitPattern: list)
        MainActor.assumeIsolated {
            guard let ctx = UnsafeMutableRawPointer(bitPattern: contextBits) else { return }
            let ticket = Unmanaged<SigsTicket>.fromOpaque(ctx).takeRetainedValue()
            let list = UnsafeMutablePointer<safepdf_sig_list>(bitPattern: listBits)
            var report: SigReport? = nil
            if status == SAFEPDF_STATUS_OK, let list {
                report = SigReport(list)
            } else if status == SAFEPDF_STATUS_ERROR {
                report = SigReport(error: errorText ?? "internal error")
            }
            safepdf_free_sigs(list)
            ticket.deliver(report)
        }
    }
}

/// Who gets a verification's outcome (retained across the C call, released once by the
/// callback).
@MainActor final class SigsTicket {
    let deliver: @MainActor (SigReport?) -> Void

    init(deliver: @escaping @MainActor (SigReport?) -> Void) { self.deliver = deliver }
}

/// The trust anchors (docs/signatures.md, "Anchor sources"): the certificate files and folders
/// the user chose, nothing else. A chosen **folder** is remembered across launches (its path in
/// the app's defaults: the app is not under App Sandbox, so no security-scoped bookmark is
/// needed) and read again at launch and at every document open, so certificates added to it
/// count; chosen **files** are kept for the session only. What is kept follows the inspector's
/// and the Tk viewer's rules (task 14.22a), decided in Lean through the C API: the folder's
/// `*.der/*.cer/*.crt/*.pem` files (any case, sorted by name, not recursive, symbolic links
/// followed; `safepdf_anchor_names`), each DER or PEM, the set bounded by `maxSigAnchors` /
/// `maxSigAnchorBytes` keeping the first certificates with a note (`safepdf_anchor_set_*`).
@MainActor enum TrustAnchors {
    /// The certificate files chosen (session only), in order.
    private(set) static var files: [String] = []
    /// The folders chosen (remembered across launches), in order.
    private(set) static var folders: [String] = []
    /// The certificates in use (DER), at most the limits.
    private(set) static var certs: [Data] = []
    /// The files read by the last load, in order.
    private(set) static var read: [String] = []
    /// What the last load could not use ("SOURCE: why": unreadable files, the limit reached).
    private(set) static var notes: [String] = []
    /// Posted after the anchors changed (every document window verifies again).
    static let changed = Notification.Name("SafePdfTrustAnchorsChanged")
    /// The largest anchor file read (bytes, `Limits.maxDerBytes`); a larger one is skipped.
    static let readCap = 4 * 1024 * 1024
    /// The most files taken from one choice.
    static let maxFiles = 1024
    /// The defaults key of the remembered folders.
    static let foldersKey = "TrustAnchorFolders"
    /// TESTS ONLY (the smoke session's `sig-now`): the time verifications use; nil: the clock.
    static var fixedNow: Date?

    /// Where the folders are remembered: the app's defaults. The self-test and a smoke session
    /// never touch them: they use the suite `SAFEPDF_TEST_DEFAULTS_SUITE` names, else nothing
    /// is remembered.
    static let store: UserDefaults? = {
        let env = ProcessInfo.processInfo.environment
        guard env["SAFEPDF_MACOS_SELFTEST"] != nil || env["SAFEPDF_MACOS_SESSION"] != nil else {
            return .standard
        }
        return env["SAFEPDF_TEST_DEFAULTS_SUITE"].flatMap { $0.isEmpty ? nil : UserDefaults(suiteName: $0) }
    }()

    /// The time a verification starts with: the computer's clock (or the test's fixed time).
    static var now: Date { fixedNow ?? Date() }

    /// The anchors' bytes (what a verification sends).
    static var data: [Data] { certs }

    /// Whether anything is chosen.
    static var isEmpty: Bool { files.isEmpty && folders.isEmpty }

    /// At launch: the remembered folders, read.
    static func restore() {
        folders = store?.stringArray(forKey: foldersKey) ?? []
        if !folders.isEmpty { load() }
    }

    /// At a document open: the folders read again (certificates added since count). Files are
    /// not read again.
    static func reload() {
        if !folders.isEmpty { load() }
    }

    /// Makes the panel's choice the anchors: the folders among `urls` (remembered) and the other
    /// files (this session); they replace the previous choice. Reads them (each read recorded
    /// in Files Touched), posts `changed` and returns the status line.
    @discardableResult
    static func set(_ urls: [URL]) -> String {
        var fs: [String] = []
        var ds: [String] = []
        for u in urls.prefix(maxFiles) {
            var dir: ObjCBool = false
            if FileManager.default.fileExists(atPath: u.path, isDirectory: &dir), dir.boolValue {
                ds.append(u.path)
            } else {
                fs.append(u.path)
            }
        }
        files = fs
        folders = ds
        store?.set(ds, forKey: foldersKey)
        load()
        NotificationCenter.default.post(name: changed, object: nil)
        return status
    }

    /// Forgets the anchors and the remembered folders (posts `changed`).
    static func clear() {
        files = []
        folders = []
        certs = []
        read = []
        notes = []
        store?.removeObject(forKey: foldersKey)
        NotificationCenter.default.post(name: changed, object: nil)
    }

    /// The status line: what is in use, then the notes.
    static var status: String {
        var s = "\(certs.count) trust anchor certificate(s) from \(read.count) file(s)"
        if !folders.isEmpty { s += "; folder(s) kept across launches: \(folders.joined(separator: ", "))" }
        if !files.isEmpty { s += "; \(files.count) file(s) for this session" }
        if !notes.isEmpty { s += "; " + notes.joined(separator: "; ") }
        return s
    }

    /// The details panel's lines about the anchors: what is in use and from where, then what
    /// could not be used.
    static var detailLines: [String] {
        var s = "Trust anchors: \(certs.count) certificate(s) from \(read.count) file(s) (File → Trust Anchors…"
        if !folders.isEmpty {
            s += "; folder(s) kept across launches, read again at every document open: "
                + folders.joined(separator: ", ")
        }
        if !files.isEmpty { s += "; \(files.count) file(s) chosen for this session" }
        s += "); no bundled list and no system store are used."
        return [s] + notes.map { "  not used: \($0)" }
    }

    /// Reads the files, then each folder's certificate files, into the bounded set; stops
    /// reading once it is full (as `Views.Signatures.loadAnchors`).
    private static func load() {
        certs = []
        read = []
        notes = []
        guard let acc = safepdf_anchor_set_new() else {
            notes = ["the core is not initialised"]
            return
        }
        defer { safepdf_free_anchor_set(acc) }
        var got: [String] = []
        func add(_ path: String) {
            guard let d = SaveController.readCapped(path, cap: readCap + 1), !d.isEmpty, d.count <= readCap else {
                _ = safepdf_anchor_set_skip(acc, path, "empty, unreadable or above 4 MiB")
                return
            }
            FilesTouched.record(.anchorRead, path)
            got.append(path)
            _ = d.withUnsafeBytes { raw in
                safepdf_anchor_set_add(acc, path, raw.bindMemory(to: UInt8.self).baseAddress, raw.count)
            }
        }
        for f in files {
            if safepdf_anchor_set_full(acc) { break }
            add(f)
        }
        for dir in folders {
            if safepdf_anchor_set_full(acc) { break }
            guard let names = try? FileManager.default.contentsOfDirectory(atPath: dir) else {
                _ = safepdf_anchor_set_skip(acc, dir, "the folder cannot be read")
                continue
            }
            FilesTouched.record(.anchorFolder, dir)
            for name in ordered(names) {
                if safepdf_anchor_set_full(acc) { break }
                let path = (dir as NSString).appendingPathComponent(name)
                // Regular files only, symbolic links followed (Op.listDir).
                let target = (path as NSString).resolvingSymlinksInPath
                guard let t = try? FileManager.default.attributesOfItem(atPath: target)[.type] as? FileAttributeType,
                      t == .typeRegular else { continue }
                add(path)
            }
        }
        var list: UnsafeMutablePointer<safepdf_bytes>?
        var n = 0
        if safepdf_anchor_set_certs(acc, &list, &n) == 0 {
            if let list {
                certs = (0..<n).map { Data(bytes: list[$0].data, count: list[$0].len) }
            }
            safepdf_free_anchor_certs(list, n)
        } else {
            _ = safepdf_anchor_set_skip(acc, "anchors", "the certificates could not be copied")
        }
        read = got
        notes = (Core.take(safepdf_anchor_set_notes(acc)) ?? "").split(separator: "\n").map(String.init)
    }

    /// A folder's anchor files in reading order (`safepdf_anchor_names`; nothing on an error).
    static func ordered(_ names: [String]) -> [String] {
        var order = [Int](repeating: 0, count: names.count)
        var count = 0
        let ok = PageText.withCStrings(names) { ptrs, n in
            order.withUnsafeMutableBufferPointer { safepdf_anchor_names(ptrs, n, $0.baseAddress, &count) == 0 }
        } ?? false
        guard ok else { return [] }
        return order.prefix(count).map { names[$0] }
    }
}

/// The menu items of the anchors (File → Trust Anchors…, Clear Trust Anchors): always
/// available, also without a document.
@MainActor final class TrustAnchorsMenu: NSObject, NSMenuItemValidation {
    static let shared = TrustAnchorsMenu()

    /// Asks for an anchor folder or anchor files (DER or PEM certificates; several at once) and
    /// takes them.
    @objc func chooseAnchors(_ sender: Any?) {
        let panel = NSOpenPanel()
        panel.allowsMultipleSelection = true
        panel.canChooseDirectories = true
        panel.canChooseFiles = true
        panel.message = "Choose the certificates you trust to identify signers (DER or PEM): a folder, "
            + "remembered and read again at every launch and document open, or files, kept until SafePDF "
            + "quits. The choice replaces the current one."
        panel.prompt = "Trust"
        if let window = NSApp.keyWindow {
            panel.beginSheetModal(for: window) { response in
                if response == .OK { TrustAnchors.set(panel.urls) }
            }
        } else if panel.runModal() == .OK {
            TrustAnchors.set(panel.urls)
        }
    }

    @objc func clearAnchors(_ sender: Any?) { TrustAnchors.clear() }

    func validateMenuItem(_ item: NSMenuItem) -> Bool {
        if item.action == #selector(clearAnchors(_:)) { return !TrustAnchors.isEmpty }
        return true
    }
}

/// The selector of File → Signatures… (up the responder chain to the document window).
@MainActor @objc protocol SignaturesCommandTarget {
    func showSignatures(_ sender: Any?)
}

/// The titlebar badge.
@MainActor enum SigBadge {
    /// The word of a badge class (the smoke session's `sig-badge`).
    static func word(_ badge: Int) -> String {
        switch badge {
        case SigReport.badgeValid: return "valid"
        case SigReport.badgeChanged: return "changed"
        case SigReport.badgeUnsupported: return "unsupported"
        case SigReport.badgeNotTrusted: return "not-trusted"
        case SigReport.badgeNotVerified: return "not-verified"
        case SigReport.badgeInvalid: return "invalid"
        default: return "none"
        }
    }

    /// The SF Symbol and tint of a badge class.
    static func style(_ badge: Int) -> (String, NSColor) {
        switch badge {
        case SigReport.badgeValid: return ("checkmark.seal.fill", NSColor.systemGreen)
        case SigReport.badgeChanged: return ("checkmark.seal", NSColor.systemOrange)
        case SigReport.badgeUnsupported: return ("exclamationmark.triangle", NSColor.systemOrange)
        case SigReport.badgeNotTrusted: return ("questionmark.diamond", NSColor.systemOrange)
        case SigReport.badgeInvalid: return ("xmark.seal.fill", NSColor.systemRed)
        default: return ("seal", NSColor.secondaryLabelColor)
        }
    }

    /// The badge's button (nil: no badge — no report yet and nothing running, or a document
    /// without signature fields). It sends `action` to `target` (the details).
    static func view(report: SigReport?, checking: Bool, target: AnyObject, action: Selector) -> NSView? {
        var text = ""
        var tip = ""
        var look: (String, NSColor) = ("hourglass", NSColor.secondaryLabelColor)
        if checking {
            text = "checking signatures…"
            tip = "SafePDF is verifying the document's signatures."
        } else if let r = report, r.badge != SigReport.badgeNone {
            text = r.badgeText
            tip = r.detail
            look = style(r.badge)
        } else {
            return nil
        }
        let image = NSImage(systemSymbolName: look.0, accessibilityDescription: text) ?? NSImage()
        let b = NSButton(title: text, image: image, target: target, action: action)
        b.isBordered = false
        b.imagePosition = .imageLeading
        b.font = .systemFont(ofSize: NSFont.smallSystemFontSize)
        b.contentTintColor = look.1
        b.toolTip = tip
        b.setAccessibilityLabel("Signatures: \(text)")
        let stack = NSStackView(views: [b])
        stack.edgeInsets = NSEdgeInsets(top: 0, left: 8, bottom: 0, right: 10)
        stack.frame = NSRect(origin: .zero, size: stack.fittingSize)
        return stack
    }
}

/// The details panel of one document window (File → Signatures…, or a click on the badge): a
/// read-only text, brought up to date with every report.
@MainActor final class SignaturesWindow: NSObject {
    private var window: NSWindow?
    private var textView: NSTextView?
    /// The text shown (the smoke session reads it; the window is never shown there).
    private(set) var text = ""

    /// Sets the text from the latest state.
    func update(report: SigReport?, checking: Bool, document: String?, checkedAt: Date) {
        guard let document else {
            text = "No document."
            textView?.string = text
            return
        }
        if checking {
            text = "Signatures of \(document)\nchecking signatures…"
        } else if let report {
            text = report.text(document: document, anchors: TrustAnchors.detailLines, checkedAt: checkedAt)
        } else {
            text = "Signatures of \(document)\nnot checked yet"
        }
        textView?.string = text
    }

    /// Shows the window with the current text.
    @objc func show(_ sender: Any?) {
        let w = window ?? makeWindow()
        textView?.string = text
        w.makeKeyAndOrderFront(sender)
    }

    /// Closes the window (its document closed).
    func close() { window?.orderOut(nil) }

    private func makeWindow() -> NSWindow {
        let w = NSWindow(contentRect: NSRect(x: 0, y: 0, width: 720, height: 520),
                         styleMask: [.titled, .closable, .resizable, .miniaturizable],
                         backing: .buffered, defer: true)
        w.title = "Signatures"
        w.isReleasedWhenClosed = false
        let scroll = NSScrollView(frame: w.contentLayoutRect)
        scroll.autoresizingMask = [.width, .height]
        scroll.hasVerticalScroller = true
        let tv = NSTextView(frame: scroll.bounds)
        tv.isEditable = false
        tv.isSelectable = true
        tv.isRichText = false
        tv.font = NSFont.systemFont(ofSize: NSFont.systemFontSize)
        tv.textContainerInset = NSSize(width: 10, height: 10)
        tv.autoresizingMask = [.width]
        scroll.documentView = tv
        w.contentView = scroll
        w.center()
        window = w
        textView = tv
        return w
    }
}
