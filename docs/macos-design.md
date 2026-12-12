# The native macOS shell — design and port plan (Phase 11)

Written 2026-11-24 from the human's brief: *the macOS port keeps the same design as the
Linux version, but it should feel new — updated, modern design and seamless use.* The spike
(task 11.1, [macos/README.md](../macos/README.md)) passed the human's feel check
("scrolling, pinch and sharpness feel pretty good"). This document is the plan for the full
port: what stays identical, what gets the modern treatment, the architecture decision that
closes task 11.2, and the task breakdown the ledger carries as 11.3a–11.6.

The Tk viewer ([docs/viewer.md](viewer.md)) stays the Linux shell, green and unchanged
(M11's second clause). Nothing in this plan touches the verified core: the shell remains
unverified and replaceable (Plan.md §8); what moves across the FFI is exactly the logic that
already has proofs or `#guard`s, so those keep applying.

## 1. What stays the same (the design)

The layout, the features and every behaviour rule of the Tk viewer, which are themselves
modelled on PDF.js:

* **Layout**: toolbar (left: sidebar toggle, page navigation, page field with labels,
  view-mode control; centre: zoom out/in and the zoom presets; right: the tools —
  Select text, Highlight, Add comment, Add text, Draw — then Save and the overflow menu),
  sidebar with the four panels (thumbnails, outline, attachments, layers), the page area,
  find with highlight-all and a match count.
* **Behaviour**: the zoom model (`Toolbar.ZoomChoice` presets, Automatic Zoom, quantised
  1/64 px/pt, `View.stepInZ`/`stepOutZ`, zoom anchored at the pointer or window centre —
  C2's `View.reanchor`), the view modes (single / continuous / facing / continuous-facing,
  odd/even spreads), page-at-a-time wheel rules, rotation, back/forward history, document
  open settings (9.r8: every open starts afresh), deep zoom by tiles (16.13: pages above the
  10 Mpx per-page cap are tiled at the real zoom), the
  budgets and ceilings (12.3), page labels, external-link confirmation.
* **Selection and marks**: whole-text selection bands (`Select.selBands`), the selection
  bubble, the Highlight pop-over and its five colours, notes with `Marks.noteAnchor`'s
  click-vs-selection rule, Add text and Draw, delete/undo/redo, the active-tool rules
  (`Toolbar.Mode`, exactly one tool pressed, Escape closes pop-overs but keeps the tool).
* **Saving**: marks written into the PDF by incremental update (C7), the first-overwrite
  prompt, Save / Don't Save / Cancel on close, the revision-retention notice, XFDF
  import/export.
* **Keys**: the macOS column of the key table in `Menu.lean` (⌘O/⌘S/⇧⌘S/⌘W/⌘Q, ⌘F with
  ⌘G/⇧⌘G, ⌥⌘G, ⌘[/⌘], ⌘↑/⌘↓, ⌃⌘S, ⌃⌘H, ⌘+/⌘−/⌘0/⌘9, ⌘Z/⇧⌘Z, ⌘.) — already designed to
  Mac conventions in task 10.9 and proven consistent by its `#guard`s.
* **Honest UI** (12.5): the trusted file-identity line in full screen, invisible-text
  counts on copy, the `repaired` flag surfaced, open-settings notes that were not honoured.

## 2. What feels new (the modern translation)

The same design, re-expressed in current AppKit. On macOS 26 the system design is Liquid
Glass (WWDC25 session 310, "Build an AppKit app with the new design"): standard toolbars
and sidebars get the glass treatment automatically when the app is built against the
macOS 26 SDK; `NSGlassEffectView` exists for custom floating controls and is absent on
older systems, so every 26-only call is runtime-gated. Deployment minimum: macOS 15 (decided
by the human in 11.6a: the pinned Lean toolchain's runtime libraries are built for 15); the app
simply looks pre-glass there.

| Tk viewer surface | Native implementation |
|---|---|
| Window + title `NAME - page k/n - SafePDF` | `NSWindow`, full-size content view, unified toolbar style; `title` = document name with the **document proxy icon** (drag the file out of the title bar), `subtitle` = `page k/n · zoom` (labels as in Tk); native full screen |
| Toolbar (40 px Tk canvas buttons, hand-drawn icons) | `NSToolbar` with standard items; **SF Symbols** icons; adjacent buttons grouped onto shared glass automatically on 26 (`NSToolbarItemGroup` where the grouping should differ); same item order as the Tk bar; no user customisation (parity) |
| Zoom drop-down, view-mode drop-down | `NSMenuToolbarItem`s backed by the same pure models (`ZoomChoice.presets`, `ViewChoice`) |
| Page field | toolbar `NSTextField`, same label/`(k of N)` rules, Enter/Escape/revert semantics from `Toolbar.pageEntry` |
| Find bar | `NSSearchToolbarItem` (collapses to an icon), match count + previous/next beside it; same search semantics and highlight-all |
| Sidebar (Tk frame, 9.r9 panels) | `NSSplitViewController` with a sidebar item — glass/vibrancy material automatic; a segmented control (SF Symbols) switches thumbnails / outline / attachments / layers; `NSCollectionView` thumbnails, `NSOutlineView` outline; ⌃⌘S and the toolbar toggle animate it |
| Canvas + scroll bars, Tcl-emulated momentum | `NSScrollView`: native momentum, rubber-banding, responsive scrolling, overlay scrollers; **live magnification** during pinch (bitmap scales in the gesture, sharp re-render at gesture end); the content scrolls edge-to-edge under the toolbar with the 26 **scroll-edge effect** |
| Blurry-then-sharp swap after zoom | the sharp image **cross-fades** over the scaled one (short `CALayer` transition) — the swap stops being visible |
| Status line (bottom strip) | no status bar (modern apps have none): page/zoom live in the subtitle; render notes, open-settings notes, errors appear (the "zoom limited to 10 Mpx" note is gone since 16.13: deep zoom is tiled) as a **transient glass pill** overlay (bottom centre, fades out); persistent flags (`repaired`, encryption) as a small titlebar accessory; the full-screen identity line stays as its own overlay (12.5 requires it) |
| Selection fill `#3874f2` at 35 % | the user's **accent colour** at 35 % over the same `Select.selBands` geometry (falls back to the Tk blue for the default accent); I-beam/hand/crosshair via `NSCursor` from `Toolbar.cursorFor` |
| Selection bubble (Tk window) | a floating glass bar (`NSGlassEffectView`, `NSVisualEffectView` before 26) with SF Symbol buttons; same contents and rules |
| Highlight pop-over, note popup | `NSPopover` anchored to the button / the mark; the note editor's modes as Tk since Phase 16 (read-only first, Return saves, ⌘Return newline, Escape / ⌘. discard or close; below) |
| Right-click menu | `NSMenu` context menu, same items |
| Menubar built from `Menu.lean` | real `NSMenu` menubar **built from the same exported table** (labels, key equivalents, enabled rules); a proper application menu (About SafePDF, Hide, Quit); File/Edit/View/Go plus the standard Window and Help menus |
| Dialogs (Tk message boxes, file dialogs) | `NSOpenPanel`/`NSSavePanel` (UTType `pdf`), `NSAlert` as **document-modal sheets** (Save / Don't Save / Cancel, external link, first overwrite) |
| Dark mode (none in Tk) | full dark-mode support: semantic colours everywhere, dark canvas around the paper-white pages (as Preview), template-rendered symbols |
| Unbundled binary, generic Dock icon | **`SafePdf.app` bundle**: Info.plist (name *SafePDF*, viewer role for `com.adobe.pdf`), `.icns` from `docs/branding/`, ad-hoc code signing. The bundle fixes the application-menu name (viewer.md's "task 11.x") and gives Finder/Dock open-with and Dock-drop for free (part of issue #14) |

Design rules, following Apple's own restraint guidance: glass only on floating controls
(toolbar, selection bubble, status pill) — never behind content; standard controls
everywhere, no custom chrome; animation only where it explains something (sidebar slide,
re-render cross-fade, find-match pulse); first page visible fast (the spike's numbers: init
~50 ms, open ~5 ms, 70–200 ms per page at 2×).

Explicitly *not* in scope for M11 (natural unlocks later): printing via `NSPrintOperation`
(the toolbar keeps the disabled placeholder, as Tk), window tabs for multiple PDFs
(issue #13 — `NSWindow` tabbing makes this cheap later), in-window drag-and-drop
(issue #14), the inspector views.

## 3. Architecture (closes task 11.2)

**Decision: one shared Lean logic layer, exported through the C API; AppKit (Swift) owns
only widgets and events.** The spike's six open questions, answered:

1. **Where the shared logic lives** — in Lean, exported. Any rule that has a theorem or a
   `#guard` (zoom stepping and re-anchoring, selection bands, hit tests and cursors, the
   marks model with undo/redo, `noteAnchor`, the save plan (C7), the key/menu/enablement
   tables, XFDF) crosses the FFI as **pure functions: state in → state out + display
   data**. The UI event loop, views and gesture recognisers are native. Nothing proven is
   reimplemented, so the proofs keep applying to the shipped behaviour.
2. **Structured data crosses as flat C structs** (glyph cells, link rects, outline rows,
   menu/toolbar tables), caller-owned, freed by one `safepdf_free_*` per type — the
   simplest shape to import into Swift. No JSON, no opaque accessor forests.
3. **Pixels**: keep the one `memcpy` for now (measured inside the spike's 70–200 ms page
   times); a retain/release pair over the Lean `ByteArray` is a later optimisation, not a
   plan item.
4. **Rendering is asynchronous via the document worker** (12.2a–d), not in-process threads:
   the C API v2 wraps `Worker.Session` — the GUI reads the file through the capped read
   (12.1) and hands bytes to a **confined worker** (seatbelt sandbox) with priorities
   (current page, neighbours, thumbnails), cancellation, a deadline kill and respawn.
   Completion callbacks land on a caller-supplied dispatch queue. The macOS app is
   sandboxed and stall-free from day one — the spike's in-process render path and its
   known limitations (single thread, no cancellation, document leak) are retired rather
   than fixed.
5. **Packaging**: `safepdf_core.h` + `libsafepdfffi.a` stay the `safe-pdf-core` C
   deliverable under `macos/` for now; promoting them to `include/` + an SwiftPM wrapper is
   deferred until someone outside this repo consumes them. Distribution signing/notarisation
   deferred likewise (ad-hoc signing for M11).
6. **Swift, not Objective-C**, for the shell (`swiftc` ships with the command-line tools;
   the C header imports through a module map; no Xcode project — `macos/build.sh` grows a
   Swift compile step). The spike's `main.m` is replaced, not extended.

Save's file I/O stays in the GUI process (as in Tk since 12.2c): the GUI holds the document
bytes, native panels and file I/O write the file. Since task 13.15 the document work behind
it runs in workers (next section).

### Opening and saving through the worker (task 13.15; the 13.12 Decision)

**One parse per open, in the worker.** The app process no longer parses the document
(`docs/safety.md` §2.4). Until 13.15 it called `Api.openBytes` three times per open on the
main thread (`Ffi.V2.openBytes`, `FfiMarks.create`, the worker) and a fourth time per saved-mark
preview (`MarksPreview.swift`).

* **Open** (`Ffi.V2.openBytes`): the capped read, then the document's session gets the bytes;
  the open asks the worker for `info` (page count, repaired, encrypted) and `docFacts` (per page
  the CropBox and `/Rotate` as the shells lay them out and the label; open settings; layers;
  attachments; protection; the saved-marks scan) and waits for both, each within the deadline —
  a stalled worker fails the open with "the document took too long (no answer within … s; its
  worker was stopped)", a document that does not open with the worker's message. Every
  synchronous accessor of `safepdf_core.h` (page count, sizes, geometry, flags, open settings,
  thumbnails, the layers toggle) answers from these facts; labels, the attachments list and the
  layers panel are delivered asynchronously from them (the C API kept its shape); an
  attachment's bytes come from the worker's `attachment i`.
* **Marks** (`FfiMarks.createDoc`, `safepdf_marks_create_doc`): the store is made from the open
  document — its saved marks are the facts' `Save.readMarks`, page count and page boxes the
  facts' — and keeps a reference to it. `safepdf_marks_create(bytes)` remains for tests and tools
  (it opens the bytes through a worker of its own).
* **Save** (`FfiMarks.saveBuild`, `safepdf_marks_save_build`): the document's worker answers
  `saveBuild store date ivSeed` (the GUI's date and `2 · Save.seedSize` random bytes) with the
  update only; the app appends it to the bytes it read (C7 by construction); a **fresh** worker
  runs `strictCheck` on `bytes ++ update` (strict reopen, read-back of every mark); then the
  existing atomic write and the reopen. A certified document's refusal keeps its own error code
  (`Save.refusal` of the facts' protection). Each wait is bounded by the deadline.
* **Preview** (`FfiMarks.preview`, `safepdf_marks_preview`): the document's worker answers
  `preview store date` with the update; `MarksPreview.swift` opens `bytes ++ update` with
  `safepdf_doc_open_bytes` — a **second session** (another worker), not an in-process parse.
* **XFDF** import and export: page count and page boxes from the facts; the XFDF bytes are
  parsed and written in the app (the 13.12 exception, under `Xfdf.Limits`), the PDF never.
* **What is left in the app process**: the capped read and the bytes it read, the
  `bytes ++ update` append, the disk-state compare and the atomic rename, the IV seed, XFDF,
  layout arithmetic on worker-supplied numbers — and the **test-only** `safepdf_test_render_sync`
  (`V2.testRender`, called by `macos/tests/core_test.c` alone), which still parses the bytes in
  process to compare the worker's pixels with the same renderer. 13.16's reach guard must list it
  as a test export or move it out of the app library.

**Threads (what is still on the main thread).** The Lean and C sides never require the main
thread: every call above blocks only the thread that makes it (bounded by the deadline), save
and preview work on a snapshot of the store taken under its lock and run without it, and
`safepdf_doc_open_file_async` (new in 13.15) runs an open on a global queue and calls back on
the caller's. Until 13.49 the Swift app called the blocking open and Save from `@MainActor`
code, so a stalled worker froze the window for up to the deadline (20 s per request; Save waits
for two workers). The change below was specified by 13.15 (which could not compile Swift on
its Linux machine).

**Status (task 13.49, made; verified by the `macos` CI job's build, self-test and
`scripts/macos-smoke.sh` cases "13.15 stalled …" and "13.49 async open/save", not on Linux):**
items 1–3 are in the code. `Document.open(_:done:)` wraps `safepdf_doc_open_file_async`
(`OpenTicket`, the callback on the main queue builds `Document(handle:url:)`); the window keeps
its document while an open runs (subtitle "opening NAME…"), drops a superseded result by an
open counter (also on close), and shows errors as before (a hook for the headless session).
`SaveController.build(_:prefix:done:)` runs the build on its own serial queue (`BuildTicket`,
the seed in a buffer the build zeroes and frees) and drops the built bytes when the store
changed meanwhile ("the marks changed while the save was being prepared; nothing was written").
`SaveController.busy` covers a Save or Save As… from the command to the reopen: Open, Save,
Save As… and XFDF are disabled meanwhile (`Commands.waitForWorker`), and the unsaved-marks
question (close, quit, opening another file) answers no with "… cancelled: a save is in
progress". What stays on the main thread: the disk-state checks, the atomic write and the
reopen's layout, as specified.

1. `DocumentWindowController.load(_:keep:)` (`macos/App/DocumentWindowController.swift`): open
   with `safepdf_doc_open_file_async(url.path, nil, DispatchQueue.main, cb, ctx)` and build the
   `Document` from the delivered handle (a new `Document.init(handle:url:)` that reads the
   synchronous accessors, all answered from the facts); show a busy state meanwhile and drop a
   result superseded by a newer open. `reopenAfterSave(_:keep:) -> Bool` becomes
   `reopenAfterSave(_:keep:done:)`; `SaveController.afterWrite` and `SelfTestSave`'s host follow.
   `Document.init(url:)` stays for the self-tests (`SelfTest*.swift`, `SmokeSession.openError`).
2. `SaveController.build(_:prefix:) -> BuiltSave?` (`macos/App/SaveController.swift`): run
   `safepdf_marks_save_build` on a background queue (as `MarksPreview.update` runs the preview:
   `safepdf_marks_retain`, `safepdf_thread_enter`, pointers as bit patterns, the result back on
   the main queue) and continue `overwriteInto` and `saveTo` (which becomes `saveTo(_:done:)`)
   in the completion; keep the disk-state checks and `writeAtomic` on the main thread after it.
   The self-tests that read `result` right after `saver.save { result = $0 }`
   (`SelfTestSave.swift`) must wait for the completion (pump the run loop until it is set).
3. Then turn `scripts/macos-smoke.sh`'s 13.15 cases into heartbeat checks (the window keeps
   handling events while the stalled open or save runs), as the Tk smoke's 12.2c case does.

**Files Touched** (task 17.8, Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions
17.1 §9). Since the Swift shell does the file I/O, the list of files the app touched is kept by
the Swift shell itself (`macos/App/FilesTouched.swift`): each open (`Document.init`, every way
in), save, XFDF export and import and attachment save records its path, and Window → Files
Touched shows the list. This is a Swift-side log, **CI-enforced, not proven** (the self-test
checks it after an open and a save; the App Sandbox and `scripts/capability-scan.py` enforce
what the app can reach); the Tk viewer's panel is the proven one, the Lean reference monitor's
log (`Effect.filesTouched_eq_fsOps`). The window is not a `Menu.Cmd`, so the C API's command
table is unchanged.

## 4. Tasks (ledger Phase 11, 11.3a–11.6)

* **11.3a — C API v2 over the worker**: document handles with retain/release (close cancels
  and drains), open from GUI-read capped bytes; async render/text-index/links/outline/
  labels/attachments/layers through `Worker.Session` with callbacks onto a dispatch queue;
  flat C structs + `safepdf_free_*`; the exported pure-logic surface (View/Select/Marks/
  Save/Toolbar/Menu tables).
* **11.3b — App scaffold (Swift)**: bundle, window, toolbar, sidebar, scroll view, menubar
  from the exported table, panels/sheets, dark mode, build script.
* **11.3c — Viewing parity**: view modes, zoom model, pinch + cross-fade, rotation, page
  field, history, open settings, subtitle/status pill, scroll-edge effect.
* **11.3d — Text and navigation parity**: selection, copy, find, links, the four sidebar
  panels, honest-UI items.
* **11.3e — Marks and save parity**: tools, bubble, pop-overs, undo/redo, XFDF, Save/Save
  As with the C7 flow.

Status of 11.3 (2026-11-24; details in [macos/README.md](../macos/README.md)):

* **11.3a — done** (11.3a1–a5): the four headers `safepdf_core.h`, `_view.h`, `_marks.h`,
  `_select.h` over refcounted documents and the confined worker, their C tests and `run_all.sh`.
* **11.3b — done** (11.3b, b2): the Swift app replacing the spike, `SafePdf.app` with ad-hoc
  signing, menubar and toolbar from the exported tables, the headless self-test.
* **11.3c — done** (11.3c1, c2): exact page geometry, zoom model, pinch, rotation; view modes and
  spreads, page field, history, open settings, subtitle, status pill, titlebar flags.
* **11.3d — done** (11.3d1, d2): selection, copy, find, links; the four sidebar panels with the
  `/PageMode` panel; native full screen with the identity strip.
* **11.3e — done** (11.3e1, e2): marks on the page (tools, bubble, notes, edit, undo); Save, Save
  As, XFDF, the unsaved-marks prompts and the preview of edited saved marks (a second document
  over its own worker).
* **11.3f — done**: docs sync; thumbnails rendered from the preview (as Tk); an attachment icon
  click opens the attachments panel on its row; the tooltip's attachment size probe.

Deviations already decided (each as the Tk viewer does, unless noted):

* External links are never opened: the sheet offers Copy Address / Cancel (as Tk).
* A drag selects on the page where it started (as Tk).
* Find reports counts per page ("hit k/c on page p", as Tk).
* The attachment size probe decodes under the viewer's limits, not Tk's 16 MB probe cap
  (`safepdf_doc_attachment_bytes` has no cap parameter; recorded under 11.3f).
* The minimum macOS (**resolved**, the human's decision in 11.6a): macOS 15 —
  `LSMinimumSystemVersion` 15.0, `build.sh` compiles and links for 15.0 (the Lean toolchain's
  `libgmp.a` / `libuv.a` are built for 15.0).

The human's decisions after the manual check (task 11.6a):

* The Lean tests do not run on the `macos` CI job (the Linux job runs them; the macOS job builds
  the native app and runs its C, self-test and smoke checks).
* The attachment size probe gap (above) is accepted.
* External links offer Copy Address only (never opened), as above.
* ⌘X / ⌘V work on marks: Cut removes the selected mark (highlight, note, free text, drawing; a
  highlight's comment with it) in one undo step and keeps it on an app-internal mark clipboard,
  its text (or the highlighted text) going on the pasteboard as plain text; Paste re-creates it
  as a new mark — at the same place on its own page, else at the same page coordinates moved
  inside the current page's CropBox — through the existing add exports in one undo step
  (`safepdf_marks_begin_group` / `_end_group`). Text fields keep their own ⌘X / ⌘V.

Fixes from the manual check (11.6a): the page field is sized for the document's widest page
label or number with "of N" right after it; the Highlight tool shows a highlighter cursor over
the page (the exported `cursorFor` rule is kept: its I-beam / arrow in Highlight mode is drawn
as the highlighter); outline, thumbnail, link, page-field and Back / Forward jumps slide to the
destination (0.3 s ease-out, at most 1.5 view heights: a farther jump first cuts to that
distance; immediate with "Reduce motion").

* **11.4 — Platform build selection + CI** (as planned): macOS builds the native shell,
  Linux keeps Tk; both non-default targets; a macOS CI job.
* **11.5 — Native smoke**: accessibility-driven scripted session mirroring
  `viewer-smoke.sh`, under the front-app watcher discipline (never activates in background
  mode, as 10.16 established for Tk); the viewer corpus session re-run natively.
* **11.6 — Feel pass with the human** (§5's checklist); fix what feels off; record the
  verdict in the ledger.

Phase 16 (notes UX, issue #32; task 16.5, Decisions 16.1 and 16.4/16.5), the same behaviour as
the Tk viewer through the C API:

* **The icon**: the rounded sticky note of 16.1(b), 14 × 14 page units (a rounded square in the
  note's colour, the upper-right corner folded, outlined `#3b3b44`, two text lines). `NoteIcon`
  draws it from the path texts of `safepdf_marks_note_glyph` (`Core.Write.Annots.noteGlyph`, the
  one geometry of the saved appearance and the Tk icon), scaled with the zoom.
* **The drag**: a press on a note's icon box seals the history; past
  `TextController.clickSlop` the icon follows the pointer (a note on text keeps its dashed quads,
  a dashed leader line runs from the first quad to the icon); the release moves the note by the
  distance dragged (`safepdf_marks_move_note`: a point note its point, a note on text — a
  highlight's comment too — only its icon), one undo step, status "note moved (⌘Z puts it
  back)". Less movement is a click: the editor opens read-only. Save writes the moved icon box as
  a note's `/Rect` and, for a highlight's comment, as its popup's `/Rect`
  (`docs/deviations-from-spec.md` D-004).
* **The editor's modes** (`safepdf_marks_note_event`, the mode kept in the store): an
  `NSPopover` that opens read-only (Edit, Delete); a just-created note opens in edit (Save,
  Cancel). Double click in the text or Edit → edit; in edit Return or Save saves and goes back
  to read-only (the popover stays), ⌘Return inserts a newline, Escape / ⌘. / Cancel discard the
  edits; read-only, Escape closes. A click away (the popover's transient close) saves an edit
  and closes; a note left blank is deleted.
* **The icon's double click** (task 16.c2, as Tk's `selectWord` and `keepNote`): a press on the
  icon of the note being shown — to drag it, or the second press of a double click — is no
  click-away: the popover's transient dismissal asks its delegate (`popoverShouldClose`), which
  keeps it open when `MarksController.keepsNote` finds the open note's icon under the press
  (`NSApp.currentEvent`, a left mouse down in the page view's window). A press with
  `clickCount >= 2` on a note's icon opens the note if it is not open and sends the mode
  machine's double-click event: the note is in edit and the popover takes the keys again.

## 5. Acceptance

**M11 (unchanged)**: the macOS app passes the M8/M9 corpus and session checks natively
(Cmd keys, momentum scroll, Retina, dark mode); the Linux Tk build stays green and
unchanged.

**Feel checklist (11.6, judged by the human)**: fast flicks through a long PDF (momentum,
rubber-band, pages catch up without stalls — the worker renders, the UI never blocks);
pinch-and-hold mid-gesture, then release (live scaling, prompt sharp cross-fade); repeated
⌘+/⌘− (anchoring, no flicker); window resize (fit modes re-render smoothly, pages stay
centred); light ↔ dark switch while a document is open; dragging between Retina and
non-Retina displays; time to first page against `lake exe viewer`; the new-feel items —
glass toolbar over edge-to-edge content, sidebar material, accent-coloured selection, the
status pill, the proxy icon.

Sources for the macOS 26 design behaviour: Apple, WWDC25 session 310 —
[Build an AppKit app with the new design](https://developer.apple.com/videos/play/wwdc2025/310/)
(automatic toolbar glass grouping, sidebar material, scroll-edge effect, `NSGlassEffectView`,
restraint guidance).
