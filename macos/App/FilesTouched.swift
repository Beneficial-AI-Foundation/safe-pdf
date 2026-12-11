// FilesTouched.swift — the Files Touched window (task 17.8): every file this app opened, saved,
// exported or imported, in order. Plan.md §6 "Phase 17 — Capability theorems"; ledger
// Decisions 17.1 §9; docs/macos-design.md "Files Touched"; macos/README.md.
//
// Honest level: this is a **Swift-side log** (CI-enforced, not proven). On Linux the Tk viewer's
// panel shows the Lean reference monitor's file log, proven equal to the trace's file operations
// (Effect.filesTouched_eq_fsOps); AppKit's file I/O is not Lean code, so here the shell records
// each access itself at the few places it touches files:
//   * opened   — Document.init(url:) (open panel, drag and drop, Open Recent, the command line,
//                the reopen after a save: every way in goes through it);
//   * saved    — SaveController.writeAtomic (Save into the opened file, Save As…);
//   * exported — the same write for Export Annotations… (XFDF);
//   * imported — SaveController.importXfdf's read of the chosen XFDF file;
//   * attachment saved — AttachmentsPanel.write (Save attachment as…).
//   * trust anchor — TrustAnchors' read of a certificate file chosen with File → Trust
//                Anchors… or found in a chosen folder (tasks 14.10b, 14.22b, Signatures.swift);
//   * anchor folder — TrustAnchors' listing of a chosen anchor folder (task 14.22b: at the
//                choice, at launch and at every document open).
// The self-test (SelfTestSave.swift) checks the log after an open and a save; the binary scan
// (scripts/capability-scan.py, CI) is the enforcement. The app is not built with App Sandbox
// (build.sh signs ad hoc, no entitlements): the GUI process is not kernel-contained (docs/safety.md).

import AppKit

/// The log (main actor: every recording site runs there).
@MainActor enum FilesTouched {
    /// What was done to the file.
    enum Kind: String {
        case opened = "opened"
        case saved = "saved"
        case exported = "exported"
        case imported = "imported"
        case attachmentSaved = "attachment saved"
        case anchorRead = "trust anchor"
        case anchorFolder = "anchor folder"
    }

    /// One access.
    struct Entry {
        let kind: Kind
        let path: String
        let time: Date
    }

    /// Every access so far, in order.
    private(set) static var entries: [Entry] = []

    /// Posted (on the main thread) after each new entry.
    static let changed = Notification.Name("SafePdfFilesTouchedChanged")

    /// Records an access to `path`.
    static func record(_ kind: Kind, _ path: String) {
        entries.append(Entry(kind: kind, path: path, time: Date()))
        NotificationCenter.default.post(name: changed, object: nil)
    }

    /// The window's lines: `N  HH:MM:SS  KIND  PATH`, one per entry, in order.
    static func lines() -> [String] {
        let f = DateFormatter()
        f.dateFormat = "HH:mm:ss"
        var out: [String] = []
        for (i, e) in entries.enumerated() {
            let n = String(i + 1)
            let pad = String(repeating: " ", count: max(0, 4 - n.count))
            let kind = e.kind.rawValue.padding(toLength: 16, withPad: " ", startingAt: 0)
            out.append("\(pad)\(n)  \(f.string(from: e.time))  \(kind)  \(e.path)")
        }
        return out
    }
}

/// The Files Touched window (Window → Files Touched): a read-only list of `FilesTouched.lines`,
/// brought up to date whenever it is shown and while it is open.
@MainActor final class FilesTouchedWindow: NSObject {
    /// The one window (made on first use).
    static let shared = FilesTouchedWindow()

    private var window: NSWindow?
    private var textView: NSTextView?
    private var observer: NSObjectProtocol?

    /// The menu item's action: shows the window with the log as it is now.
    @objc func show(_ sender: Any?) {
        let w = window ?? makeWindow()
        refresh()
        w.makeKeyAndOrderFront(sender)
    }

    /// The text shown: a heading line, then the lines.
    static func text() -> String {
        let ls = FilesTouched.lines()
        let head = "\(ls.count) file access(es) by this app since it started (a log kept by the app's "
            + "Swift code: CI-enforced, not proven)."
        return ([head, ""] + ls).joined(separator: "\n")
    }

    private func refresh() {
        textView?.string = Self.text()
    }

    private func makeWindow() -> NSWindow {
        let w = NSWindow(contentRect: NSRect(x: 0, y: 0, width: 760, height: 420),
                         styleMask: [.titled, .closable, .resizable, .miniaturizable],
                         backing: .buffered, defer: true)
        w.title = "Files Touched"
        w.isReleasedWhenClosed = false
        let scroll = NSScrollView(frame: w.contentLayoutRect)
        scroll.autoresizingMask = [.width, .height]
        scroll.hasVerticalScroller = true
        scroll.hasHorizontalScroller = true
        let tv = NSTextView(frame: scroll.bounds)
        tv.isEditable = false
        tv.isSelectable = true
        tv.isRichText = false
        tv.font = NSFont.monospacedSystemFont(ofSize: NSFont.smallSystemFontSize, weight: .regular)
        tv.textContainerInset = NSSize(width: 8, height: 8)
        tv.autoresizingMask = [.width]
        tv.isHorizontallyResizable = true
        tv.textContainer?.widthTracksTextView = false
        tv.textContainer?.containerSize = NSSize(width: CGFloat.greatestFiniteMagnitude,
                                                 height: CGFloat.greatestFiniteMagnitude)
        scroll.documentView = tv
        w.contentView = scroll
        w.center()
        window = w
        textView = tv
        observer = NotificationCenter.default.addObserver(forName: FilesTouched.changed, object: nil,
                                                          queue: .main) { _ in
            MainActor.assumeIsolated { FilesTouchedWindow.shared.refresh() }
        }
        return w
    }
}
