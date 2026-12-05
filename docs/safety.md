# safe-pdf — the safety account

What safe-pdf does for safety, how that compares with other projects attacking the same
problem, and what would raise the degree of safety further. Status date: 2026-11-23 —
milestones **M0–M8 met their recorded exit criteria** — a mix of machine-checked proofs and
measurements (see [progress.md](../progress.md) for which is which); M9's remaining clause
(Acrobat/Okular validation) is unchecked.
Companion documents: [comparison.md](comparison.md) (the full side-by-side tables against
other projects) and [safedocs-comparison.md](safedocs-comparison.md) (the SafeDocs/DaeDaLus
deep dive). Revised 2026-11-23 to incorporate corrections from an independent security
review of commit `1c7927a`.

## 1. The threat

A PDF reader executes a complex, attacker-chosen program: tokenizers, a cross-reference
graph, compression filters, font interpreters, a graphics language. Historical exploits
cover every layer: FORCEDENTRY entered iMessage through a JBIG2 decoder, Duqu through a
TrueType font parser, countless CVEs through Flate/JPEG/XFA parsing in C engines; crafted
xref cycles hang mainstream readers (Bogk & Schöpl 2014); decompression bombs exhaust
memory; shadow attacks exploit ambiguous incremental updates; JavaScript and launch actions
turn documents into droppers. The defender's problem is not one bug but a *class* of them.

## 2. What safe-pdf does

### 2.1 Remove the attack surface that cannot be made safe

No JavaScript, no AcroForm/XFA forms, no launch actions or `GoToR`, no embedded-file
execution, no multimedia/3D, no network access ([Plan.md](../Plan.md) §1). Most historical
PDF exploit chains need one of these; here there is nothing to exploit.

### 2.2 Prove the rest

The core (`SafePdf/Core/`, `Spec/`) is pure Lean 4 — no `IO`, no `partial`, no `unsafe`,
no panics, no `sorry` — and the properties are machine-checked theorems, not goals:

| Property | Status today | Key evidence |
|---|---|---|
| S1 memory safety | holds | Lean type system; CI hygiene guard; axiom audit (`propext`/`Classical.choice`/`Quot.sound` only) |
| S2 totality on **any** input | **proven** | `loadChain_terminates` (no fuel); xref `/Prev` cycles, cyclic `/Length`, self-containing object streams, `/Kids` cycles all rejected with `Error.cycle` in < 0.01 ms (M2) |
| S3 resource bounds | **proven**, per operation | decode output + work bounds (`decodeStream_size_le`, `flateDecodeW_steps_le`), a decode budget threaded through the open, ops/page bounds; 74 decompression-bomb cases rejected with `limitExceeded` (M3). Each per-page API call starts a **fresh** budget, so repeated calls (concurrent renders, thumbnails) multiply it; since 12.3 the viewer's work in flight is reserved in one pool and a search shares one allowance, and the worker has OS memory/CPU fences; since 12.3b the live Tk photos have their own pool, Save and XFDF export reserve their output, a page image is capped at 10 Mpx and each worker request has one decode budget (§5 item 0c) |
| S4 no ambient authority | holds | the core's type contains no `IO` — compiler-checked |
| S5 unverified-code isolation | holds (vacuously strong) | no FFI decoders at all: even JPEG is pure Lean in `Quarantine/`, held to core hygiene rules — a source-code boundary, not a process one: everything runs in the viewer process (§5) |
| S6 unambiguity | **proven** | one winner per object id across incremental updates, newest-revision-wins (`Spec.Unambiguous`) — the *ambiguity* half of shadow attacks: it settles which revision we display; signatures and other viewers' precedence rules are out of scope |
| S7 local, visible failure | holds | structured `Error` values; page-local failure; `repaired` flag |
| S8 never modify in place | holds | explicit save emits `bytes ++ update` to a new file (or atomic temp+rename after the user confirms); the original bytes are a prefix |
| C2/C3/C6 text & geometry | **proven**, scoped | coordinate round-trips, glyph provenance; C6 (`pageText_glyphs`, stated for page content with annotations off) ties extracted glyphs to the same interpreter pass that renders — a *provenance* theorem: invisible text (`Tr 3`, OCR layers) is kept by default (`includeInvisible`), so search and copy can surface text not visible on the page |
| C5 spec ↔ implementation | **proven** | lexer, object parser (round-trip `parseObject_print`), interpreter (`step_iff_exec`) each proven ≡ their denotational spec |
| C7 conservative writes | **proven**, per rule | `writeAnnots doc marks = bytes ++ update`; for the add-only writer the strict re-parse yields every original object unchanged (xref-entry *and* value level: `c7`, `c7Value'`); edit/delete (`c7Update`) supersedes objects by design, and the preserved prefix means a deleted note's text stays recoverable in the file (§4); validated by re-opening before anything is written |
| Raster faithfulness | tested, not proven (by design) | pixel differential vs MuPDF: 2,435/2,450 corpus pages within threshold (99.39%, M7) |

### 2.3 Architecture that keeps the proofs meaningful

* **Typed boundaries**: once xref resolution produces an object, downstream layers receive
  Lean structures, never raw byte offsets — parsing bugs cannot be re-triggered.
* **Every recursion is measured**: `/Prev` chains, object streams, page tree, form
  XObjects, Type 3 glyphs, patterns, CMap chains — visited sets or proven fuel (§5.2).
* **Repair is quarantined**: the lenient path (proven total and bounded) runs only when the
  strict parser fails, and its output must pass the same strict validation, flagged
  `repaired := true`.
* **The shell is thin and outside the TCB for document data**: Tk UI code makes no parsing
  decisions; its Tk-free logic modules carry `#guard`s and theorems (e.g. the proven
  injection-free `Tcl.quote`, so no document data is ever spliced into script text; URI
  links are never auto-opened and are displayed as proven-printable ASCII).
* **The write path is held to the same bar**: the annotation writer is a core function with
  C7; encrypted files are annotated with the document's own handler; the result is strictly
  re-parsed before a byte reaches disk.

### 2.4 The confined document worker (tasks 12.2a, 12.2b)

The `worker` executable (`SafePdf/Shell/Worker/`) receives a document as **bytes** over
stdin and answers render, text, outline and link requests over stdout; the client starts it
with an empty environment and `/` as working directory, and can kill it at any time. Since
12.2b it confines itself before it reads its first request (`Sandbox.prepare`,
`c/worker_sandbox.c`):

1. **Environment**: a non-empty environment makes it refuse to serve (exit 3). The client
   passes none (`inheritEnv := false`), so `$HOME`, bib-lean's token and any credential of
   the GUI never reach the process that parses untrusted bytes.
2. **Fonts first**: the substitute fonts are read from the fixed system font directories,
   every file in full, *before* confinement (measured: worker startup 7.8 → 13.0 ms median
   on an M-series Mac, i.e. ~5 ms for 14 faces plus the sandbox; the first `openDoc` no longer
   reads them). Parsing them stays lazy and pure.
3. **Sandbox**, irreversible, before any request:
   * **macOS**: `sandbox_init` with the SBPL profile `(version 1) (deny default)` — nothing
     is allowed: no file read or write (not even of the font files already read), no
     directory listing, no network, no process exec/fork, no Mach/XPC lookup, no POSIX IPC,
     no IOKit, no sysctl. Reading and writing the descriptors it already holds
     (stdin/stdout/stderr), allocating memory and starting threads are not sandbox
     operations and keep working. `sandbox_init` is deprecated API but works on macOS 26
     (Chromium's renderer sandbox uses the same mechanism).
   * **Linux** (**untested**: written on macOS, never run on Linux yet): `PR_SET_NO_NEW_PRIVS`
     and a seccomp-bpf allowlist applied to every thread (`SECCOMP_FILTER_FLAG_TSYNC`):
     read/write/readv/writev/close/lseek/fstat on existing descriptors, memory
     (mmap/munmap/mremap/mprotect/madvise/brk), threads (futex, `clone` only with
     `CLONE_THREAD`, `clone3` → ENOSYS so glibc falls back), signals to itself only,
     clocks/sleep/getrandom, exit. Everything else — `open`/`openat`/`openat2`, `socket`,
     `connect`, `execve`, `fork`, `ptrace`, `kill`, `ioctl`, `pipe` … — fails with EPERM;
     a foreign architecture or an x32 call kills the process. `newfstatat`/`statx` are
     allowed because glibc implements `fstat` with them, so a compromised worker can learn a
     path's *metadata* (existence, size, times), never its contents. Landlock and `bwrap`
     are not used: seccomp already removes every call that opens a path, and Landlock
     cannot be applied to the runtime's existing threads. Before the filter (task 12.c1) the
     worker sets `RLIMIT_CORE` to 0 and `PR_SET_DUMPABLE` to 0 — no core dump, and no
     `ptrace` attach or `/proc/<pid>/mem` read by other processes of the same user — and
     installs `SIGXCPU`/`SIGABRT` handlers that write one line to stderr and re-raise the
     signal with its default action.
   * **Resource fences** (task 12.3; Linux redone in 12.c1), installed before the sandbox:
     a **watchdog thread** reads the process's private resident memory every 10 ms and ends
     it (exit 6, one stderr line) above the ceiling — macOS `phys_footprint` (`task_info`),
     Linux resident − shared pages of `/proc/self/statm`, read through a descriptor opened
     before confinement (`lseek` + `read`; it shows the worker its own memory counters and
     nothing else). Linux adds a kernel backstop relative to the mappings at startup:
     `RLIMIT_DATA` = startup + 2 × ceiling, `RLIMIT_AS` = startup + 4 × ceiling. Absolute
     limits (12.3's `RLIMIT_DATA` = ceiling, `RLIMIT_AS` = 2 × ceiling) broke the worker on
     Linux CI: the Lean runtime's allocator (mimalloc 3, eager commit on overcommit systems)
     maps 1 GiB arenas read-write up front, so every later mapping failed (the probe child
     aborted, a 2048 MiB worker died on a 124 MB render). The watchdog measures pages
     actually used; its overshoot is what the worker can touch in 10 ms, and a compromised
     worker could stop it — the client's 20 s deadline kill does not depend on the worker.
     **CPU**: `RLIMIT_CPU`, re-armed before every request to the time used so far + the
     per-request seconds + 1; crossing it sends `SIGXCPU`. On Linux the worker is
     non-dumpable for this reason too: with a pipe `core_pattern` (apport, systemd-coredump)
     the kernel streamed the dying worker's reserved arenas to the helper and the fenced
     request "timed out" at 20 s instead of ending at ~2 s (CI run 45303741160).
   * **Diagnostics** (12.c1): a confined worker writes one stderr line naming its
     confinement and fences; a failed startup step, the watchdog, `SIGXCPU` and `SIGABRT`
     each write one line too. The client discards stderr; the probe and the `worker` suite's
     fence checks print it.
   * **Anything else** (another OS, a Linux build without the kernel headers or on an
     architecture other than x86-64/arm64): confinement fails.
4. **No unconfined fallback**: if any step fails the worker exits (3: environment, 4:
   sandbox) without reading a request. There is **no debug escape** in `worker` — no flag
   and no environment variable (the environment is empty anyway). The unconfined *control*
   mode exists only in the separate test executable `worker-probe`.

**Evidence** (`scripts/worker-confinement-test.sh`, suite `worker-confinement`): a probe
child started exactly as the client starts the worker is denied reading `/etc/hosts`,
re-reading a font file it read at startup, creating a file in `/tmp`, listing `/`,
connecting to a listening socket on 127.0.0.1, seeing the parent's `SAFEPDF_PROBE_TOKEN`
and spawning `/bin/echo`, while a thread and a render still work; an unconfined control
child is allowed all of these, so the probes detect access. The `worker` suite renders
byte-equal to in-process rendering through the confined worker.

**What is not confined, or not yet**:
* Font files on disk are parsed after confinement but were *read* before it: a malicious
  file planted in a system font directory is still parsed — by the verified font code, in
  the confined process.
* The confined worker can still burn CPU and memory up to the core's limits, write
  anything to its stdout (the client caps and decodes every frame) and to stderr; the
  client's deadline kill is the bound on time.
* Descriptors inherited from the parent stay usable; the client passes only
  stdin/stdout/stderr.
* The GUI process itself (Tk, the C shim, clipboard, saves, bib-lean's token) is not
  sandboxed (item 7 below). Since 12.2c/12.2d it no longer renders, extracts text or
  resolves links in-process (when the worker runs), but as of 2026-12-04 it still **parses the
  document itself** for the facts it needs at open, at Save and for previews. The inventory
  (task 13.12, 23 call sites in both shells, timed on the long-structure adversarial files):
  * **Tk viewer**, UI thread: ~~the open parse (`Inspect.load`, `Views.Pages.docOf`; about
    90 ms on a 100k-key catalog), saved marks (`Save.readMarks`), page labels, attachments
    list and bytes, layers configuration, open settings~~ — **done (task 13.14a)**: the open
    reads the bytes through the cap and fills the window from the worker's `docFacts`;
    attachment bytes come from `attachment i`; the open waits at most 100 ms on the UI thread
    and one past the worker deadline ends with "cannot open: the document took too long". ~~—
    with a preview shown or without the worker — page text and links on pointer motion (3–3.8 s
    on hover on two adversarial files)~~ — **done (13.14a)**: pointer motion asks the worker
    (also during a preview) and never extracts in this process. ~~At open it also waits on the
    worker's outline for up to the 20 s deadline on the UI thread~~ — **done (13.14a)**: the
    outline is asynchronous. bib-lean's open before the window and its page text/text index
    (`Launch`, `Sync.pageInfo`) go through a worker session too (13.14a). ~~`Save.preview` on
    every edit of a saved mark (a strict reparse), `Save.build` with its strict reopen and
    read-back (145 + 87 ms on the wide catalog), on a parse of the read bytes made on first use
    (`Viewer.localDoc`)~~ — **done (task 13.14b)**: Save, Save As…, Save to library and
    bib-lean's probe/self-test saves take the update from the document worker's `saveBuild`
    (IV seed and date from the GUI), append it to the bytes read, write the temporary file, run
    `strictCheck` in a fresh worker and only then rename; the window keeps running while it
    waits (a stalled worker ends at the deadline, nothing written); the preview of edited saved
    marks is the worker's `preview` update, rendered from `bytes ++ update` by a second worker
    session while text and links stay with the first; `Viewer.localDoc` and
    `Launch.Opened.forSave` are gone; opening a file while another open is stalled no longer
    waits for the deadline (`Session.ensureClient`). A release build parses nothing in the
    viewer process; what remains is the development build's in-process fallback (`viewer-dev`)
    and smoke-only comparisons.
  * **macOS app** (until task 13.15): `Api.openBytes` three times per open on the main thread
    (the document, the marks model, and the worker), a fourth time per saved-mark preview; Save,
    XFDF import and export on the main thread. **Since 13.15** the app process parses nothing
    (`docs/macos-design.md` §3, "Opening and saving through the worker"): the open waits for the
    worker's `info` and `docFacts` (one parse per open, in the worker; every synchronous C
    accessor answers from those facts), the marks store is built from the facts' saved marks,
    attachment bytes come from `attachment`, Save is `saveBuild` in the document's worker +
    `bytes ++ update` in the app + `strictCheck` in a fresh worker, previews are `preview` in the
    document's worker opened in a second session, XFDF takes page boxes from the facts. Each wait
    is bounded by the deadline (a stalled worker fails the open or the save with "the document
    took too long"). Left in the app process: the test-only `safepdf_test_render_sync` (parses
    and renders in process for `macos/tests/core_test.c`'s pixel comparison; the app never calls
    it). Still on the main thread: the Swift app calls the (now bounded) blocking open and Save
    from `@MainActor` code, so a stalled worker freezes the window up to the deadline; the C API
    has `safepdf_doc_open_file_async` and a lock-free save for the Swift change that moves them
    off it (listed in `docs/macos-design.md`).
  * **In-process fallback** (Tk only): with `SAFEPDF_VIEWER_WORKER=0` or a missing worker
    executable, renders run on a GUI-process thread (the 1M-segment adversarial page: 59 s
    before the render work allowance stops it) and text, links and outline on the UI thread;
    a worker that fails the outline falls back to an in-process outline parse. macOS has no
    fallback (the open fails with an error). **Changed (task 13.14a):** the release `viewer`
    has no fallback — a missing worker refuses the open, `SAFEPDF_VIEWER_WORKER=0` is ignored
    (said on the status line); only the development build `viewer-dev` keeps it, always said on
    the status line; no build reads the outline in-process after a worker failure ("outline
    unavailable: …"). **Since 13.16 the switch is at compile time:** the in-process operations
    are one record, `Fallback.InProcess.ops` (`SafePdf/Shell/App/Fallback.lean`), installed only
    by the root of `viewer-dev` (`Fallback.install`); the viewer calls them through that record,
    never by name, so the release program contains no reference to them (the reach guard
    checks it).

  **Decided (13.12, Decisions 2026-12-04):** the worker serves all of it — document facts at
  open (page boxes, rotation, labels, open settings, layers, attachments, protection, the
  saved-marks scan), attachment bytes, the save's update (`saveBuild`: the worker writes the
  update only; the GUI passes the IV seed), the strict check of `bytes ++ update` in a fresh
  worker, and previews in a second worker session — so that no GUI code reaches the parser,
  interpreter, rasterizer or writer (the reach guard of 13.16). What stays in the GUI, with
  its bound: the capped file read and the bytes it read; assembling `bytes ++ update` (the C7
  prefix holds by construction, since the only worker-produced bytes ever written are the
  update appended to bytes the GUI read itself); the disk-state compare and the atomic
  rename; the IV seed; XFDF parsing and writing (XFDF bytes, not the PDF, under
  `Xfdf.Limits`); layout arithmetic on worker-supplied numbers. The release builds keep **no
  in-process fallback** (pending the human's confirmation, see the ledger's Blocked list).
  Implemented by tasks 13.13–13.16: 13.13a/b (the requests) and 13.14a (the Tk open, outline,
  hover, bib-lean and the fallback switch) and 13.14b (the Tk Save and preview) are done, as
  marked in the bullets above, and so is the macOS shell's Lean side (13.15; moving its Swift
  open and Save off the main thread is task 13.49).

  **The reach guard is done (task 13.16)**: `scripts/envscan.lean --reach`, run by
  `scripts/check-hygiene.sh` (about 0.6 s of its run; the whole guard about 5.5 s). It walks the
  call graph of the compiled definitions (the constants in definition values, plus
  `@[implemented_by]` targets, `_unsafe_rec` twins and `@[csimp]` replacements; not theorems or
  types) from the release Tk viewer's `main` (`apps/SafePdfViewer.lean`, with `viewer
  --biblean`) and from every `@[export]` of the macOS C API's modules and their imports (plus
  every `initialize` of the `SafePdf*` modules each imports), and fails on any path to
  `Core.Open.*`, `ObjParse.parseObject`/`parseIndirect`, `Parse.parseObjectAt`,
  `Content.runBytes`, text extraction (`Text.extractDocPage`, `Annot.extractDocPageAnnots`), the
  page renderers (`Raster.Glyph.renderDocPage*`, `renderPage*`), the writer (`writeAnnots` and
  every `Core.Write` function on a parsed document), `Api.openBytes`, or the Tk in-process
  fallback (`Fallback.InProcess.*`). It prints a shortest path for each. Its exceptions, each
  listed in the scan with its reason and with the number of targets behind it:
  * `Shell/App/Xfdf.lean` (13.12): parses XFDF bytes, not the PDF, under `Xfdf.Limits` — reached
    by both shells, no target behind it;
  * `ByteArray.append`, the `bytes ++ update` assembly of a save (13.12): not an entry point,
    listed for completeness — no target behind it;
  * `Viewer.SmokeLocal.*`, the smoke test's comparisons (`SAFEPDF_VIEWER_SMOKE` only: the
    worker's page text, links and render time against this process's, and reading a saved file
    back): **listed**, since `scripts/viewer-smoke.sh` drives the release binary; the scan also
    checks that they are reachable only through the smoke dispatcher `Viewer.smoke`;
  * the macOS test-only export `safepdf_test_render_sync` (`Ffi.V2.testRender`, for
    `macos/tests/core_test.c`'s pixel comparison): **left out of the roots** (it cannot leave the
    archive without a new `lakefile.lean` target), and the scan checks that `macos/App` never
    names it;
  * the Tk in-process fallback (the former `Fallback.openLocal`, `Save.preview`, `Save.buildNow` and the
    in-process render, text, links, outline and attachment calls): **moved out** — one record
    installed only by `viewer-dev`, which is not a root (run on it, the scan reports
    `Fallback.InProcess.ops`).
  The self-test (`scripts/test-hygiene.sh`) plants a GUI module calling `Api.openBytes`
  (fixture `reach-openbytes`, which fails the guard with its path) and a clean one with the
  append, XFDF parsing and the worker's facts (`reach-clean`, which passes).
* Running the worker inside an already sandboxed app (e.g. a future App-Sandboxed macOS
  shell) may make `sandbox_init` fail; the worker then refuses to serve (task 11.x decides).

### 2.5 Evidence beyond the proofs

Proofs show we meet *our* spec; testing ties the spec to the world (§7): differential
testing against qpdf (71,854/71,854 objects, 2,450/2,450 pages agree), MuPDF and pdftotext
(text similarity 0.9949; 5.7 M glyph positions within tolerance), pixel diffs, continuous
fuzzing (no panics — as the totality proofs predict), the adversarial suite (Bogk cycles,
bombs, hostile names), a corpus dashboard where regressions block merge, and CI that greps
the core for forbidden constructs and audits axioms on every build.

## 3. How this compares

Four groups attack the "hostile PDF" problem (full tables in [comparison.md](comparison.md)):

1. **Formal PDF work** (Bogk & Schöpl, Li et al., Caradoc, SafeDocs/DaeDaLus): parsers or
   validators only, none proving resource bounds, none touching rendering or text. SafeDocs
   is the strongest: generated memory-safe parsers, and its PDF parser was the only one
   found defect-free in red-teaming. The hand-written driver code around generated parsers
   (xref walking, object streams) is where generation-based guarantees stop — and where our
   theorems live ([safedocs-comparison.md](safedocs-comparison.md)).
2. **Memory-safe implementations** (pdf.js): inherits safety from the JS runtime, but no
   totality or bounds (cyclic-xref hangs are ad hoc), and its text layer is a separate pass
   from rendering, so displayed and extracted text can diverge silently; our C6 ties them to
   one pass — provenance, though not visibility (§2.2).
3. **Hardened native engines** (MuPDF, pdfium, Poppler): decades of CVEs mitigated by
   fuzzing and process sandboxes; guarantees are empirical only.
4. **Containment** (Dangerzone, Chrome's pdfium sandbox): assume compromise and contain it.
   Chromium's sandbox keeps a full interactive viewer; only Dangerzone's pixel
   reconstruction is lossy — containment itself is not. Our *core* has nothing to contain
   (no IO by type), but the viewer process — Tk, the C shim, clipboard, saves, bib-lean's
   token — does, which is why process isolation composes with our approach (§5).

What no other project provides: machine-checked termination of full xref resolution,
proven decompression-bomb rejection, proven unambiguity across revisions, same-pass text
provenance (C6), a repair path proven total and bounded that never overrides a strict parse
— and an *annotation writer* with machine-checked conservativity theorems (C7).

## 4. Residual trust (what a honest attacker model still includes)

* **The Lean kernel and compiler.** Theorems are checked by Lean's kernel (small, but
  trusted); the Lean→C compiler and runtime are entirely unverified — a miscompilation
  could break a "proven" property at runtime.
* **The C shim and Tk.** `c/tk_shim.c` and the Tcl/Tk libraries are C in the shell process.
  They never parse document bytes, but they share the address space with everything else.
* **The OS sandboxes.** The worker's confinement (§2.4) trusts the macOS seatbelt (a
  deprecated, undocumented profile language) and Linux seccomp, plus the small
  `c/worker_sandbox.c` that installs them; the Linux filter has not been run yet.
* **Our spec of ISO 32000.** Proofs are against our reading of a loose spec; differential
  testing and `deviations-from-spec.md` are the mitigation, not a proof.
* **Floats in the rasterizer.** The ℚ model is the proven reference; the compiled float
  path is tested (by design).
* **Crypto primitives** (RC4, AES, MD5/SHA-2): tested against published vectors, not proven;
  encrypted updates derive AES IVs deterministically (the pure core has no randomness), so
  identical plaintext at the same object position can repeat ciphertext across updates.
* **Invisible text is text**: extraction keeps invisible runs (OCR layers) by default; a
  search hit can have valid provenance yet be invisible on the rendered page.
* **Deleted annotations persist**: the C7 byte prefix means prior revisions — a removed
  note's text included — stay recoverable in the saved file.
* **Limits configuration**: the S3 theorems are relative to `Limits`; absurd limits would
  weaken them (defaults are measured, e.g. 256 MiB decode budget).
* **Process**: one project's self-run tests; no independent red team or audit yet.

## 5. Raising the degree of safety

Ordered roughly by value per effort. The first group is adopted from the independent
security review; those items protect the user even if every current theorem is correct.

### Fix the boundary gaps first (adopted from the independent review)
0a. **Capped reads and true strict mode**: `Api.openFile` stats the file and then reads it
    whole (`readBinFile`), so a growing file allocates before rejection — share the
    inspector's capped read with the API, XFDF import and the overwrite comparison; and make
    `allowRepair := false` *skip* repair work instead of rejecting a repaired result after
    parsing (`repairRefused` rejects post-parse today).
0b. **A stoppable, restricted document worker**: run the core plus document-derived font and
    image processing in a child process the GUI can kill; broker file, clipboard, save and
    bib-lean access in the GUI; keep the library token out of the child. *Status:* the
    worker exists and confines itself (macOS tested, Linux untested; §2.4); the viewer moves
    onto it in task 12.2c.
0c. **Budget a whole user operation**: reserve memory for concurrent page buffers, thumbnails
    and caches before dispatch, and carry one shared work allowance through a search, export
    or render — per-call budgets reset today, so concurrency multiplies them.
    *Status (task 12.3):* the viewer reserves every render, thumbnail and text request in one
    pool (512 MiB, proven never exceeded, releases proven idempotent) before dispatch; a search
    shares one allowance (400 pages, 60 s); the worker has a memory ceiling (a private
    resident memory watchdog on macOS and Linux, plus baseline-relative `RLIMIT_DATA` /
    `RLIMIT_AS` on Linux; §2.4) and a per-request
    `RLIMIT_CPU` next to the 20 s deadline; a CI scenario checks the published RSS ceilings
    (`docs/viewer.md`, "Budgets and ceilings").
    *Status (task 12.3b):* the live Tk photos (page photos, thumbnails) are reserved in a
    second pool (352 MiB; a page in view evicts photos of pages not in view, proven to fit
    afterwards, else is refused with a message; neighbours wait); a page image is capped at
    10 Mpx, so the interleave scenario's 600–800 % phase stays under the viewer's 1024 MiB
    (measured 816–931 MiB on macOS; 2.6 GiB before); Save and XFDF export reserve their expected
    output (original bytes plus the update) in the work pool and are refused cleanly when it
    does not fit; each worker request makes one `Filter.Budget` and threads it through
    everything it decodes (no request spans pages; the budget is deliberately not carried
    across requests, which would break the equality of worker and in-process results).
    Still open: the open document's bytes and parse are bounded by `maxInputBytes`, not a pool;
    the allocator's retention of freed memory is measured, not modelled.
0d. **Fresh IVs for encrypted updates**: supply OS randomness at the shell boundary and pass
    it into the pure writer; set an explicit policy for legacy RC4 writes.

### Close the stated proof gaps
1. **C4 conservativity as a theorem** — proven today is *precedence* (a successful strict
   open wins, `openBytes_strict`), not equivalence: the golden fixture
   `Tests/golden/xref/repair-diff.pdf` shows an independent repair scan yielding a different
   object map on a strict-openable file. A real C4 needs explicit hypotheses about which
   files and which observations must agree.
2. **Error bounds for the rasterizer's numeric surfaces** vs the ℚ model (Plan §4 "if
   feasible") — targeted, not blanket: fill and stroke already run on integer fixed-point
   with grid-rounding lemmas, so the work is bounding the places floats actually enter
   (transforms, flattening tolerances).
3. **Crypto functional correctness** — prove RC4/AES/SHA-2 against executable specs
   (HACL*-style); they are small, pure Lean already. Alternatively adopt a verified
   implementation as differential oracle in CI.
4. **Reading-order heuristic**: keep tested (there is no spec for "reading order"), but pin
   it with property tests (monotonicity lemmas partly exist via C3).

### Shrink the trusted computing base
5. **External proof checking in CI**: re-check the whole development with an independent
   checker (lean4lean) so the trusted base is the small kernel algorithm, not the Lean
   implementation.
6. **Probe the unverified compiler**: run the test suites both interpreted and compiled and
   diff results (cheap, catches Lean→C codegen bugs in our hot paths); track verified-
   codegen work in the Lean ecosystem.
7. **Process-isolate the shell**: run the viewer under an OS sandbox profile — no network,
   read access to the opened file, write access only to the chosen save target (macOS App
   Sandbox / Landlock + seccomp on Linux). This is Dangerzone-style defense in depth *on
   top of* the proofs: it contains Tk/C-shim compromise, which the proofs do not cover.
8. **Audit the C shim**: it is small by design; keep it reviewable, consider generating the
   event-dispatch tables from Lean.

### Strengthen the evidence
9. **Independent adversarial review**: an external red team or audit of core + writer + 
   shell (SafeDocs had DARPA's red team; we have only self-run suites), and a public bug
   bounty once released.
10. **Fuzzing at scale**: OSS-Fuzz onboarding; structure-aware fuzzers for fonts, filters
    and now the *writer* (fuzz marks and documents, assert C7's runtime counterpart);
    add veraPDF and Arlington PDF Model cross-checks of both parsed and written files to
    catch spec misreadings our differential trio shares.
11. **Hostile corpus**: extend the adversarial suite with in-the-wild exploit samples
    (FORCEDENTRY-class JBIG2, shadow-attack suites, polyglots) — all should die on the
    excluded-feature or limit paths; document each.

**What exists now (task 12.6).** The rig for items 5, 6 and 10 is in `scripts/`; its CI jobs
(`lean4lean`, `compiled-vs-interpreted`, `viewer`, and the pinned-corpus positions/pixels steps)
are in `.github/workflows/ci.yml` since 2026-11-24.
* Item 5: `scripts/lean4lean-check.sh` fetches lean4lean at a pinned commit (its `master`
  targets our v4.36.0), SHA-256-verified, builds it from a fresh directory and re-checks every
  `SafePdf.*` module from its `.olean`. lean4lean is derived from the C++ kernel, so this is a
  second implementation, not an independent theory. Local run (2026-11-23): all 114
  modules re-check, after raising lean4lean's fuel limits. Upstream selects modules by name
  prefix and replays the matches on parallel tasks; that mode segfaulted (macOS
  intermittently; Linux CI every time on the four parents `Core.Crypt`, `Core.Doc`,
  `Core.Xref`, `Core.Filter`, whose submodules it also matches, with the fuel-raised
  recursion deeper than a task thread's fixed stack). The script now builds a small driver
  beside lean4lean (`l4lexact`, same `Replay.replayFromImports`) that checks exactly the
  named modules on the main thread, under `ulimit -s unlimited`, one process per module, so
  each parent is checked on its own declarations. Run 2026-11-24 (macOS): all 132 modules
  pass. A kernel rejection prints `FAIL`, a tool crash `CRASH`, a time-out `TIMEOUT` (the
  job has a time cap); all fail the job.
* Item 6: `scripts/compiled-vs-interpreted.sh` runs the suites compiled (`lake exe tests`) and
  in the IR interpreter (`scripts/interp-suites.lean`) and diffs them suite by suite.
  Locally the 21 suites of its default set agree (~7 min interpreted); the raster property
  suites are too slow interpreted for CI so far, and `adversarial` asserts wall-clock bounds.
* Pinned corpus: `scripts/corpus/pinned.txt` (16 manifest ids, every producer family, ~15 MB)
  feeds the pixel and glyph-position comparators and the viewer smoke and corpus runs.
* Item 10: `docs/oss-fuzz.md` is the onboarding plan (targets, harness, `build.sh`,
  `project.yaml` draft, blockers); nothing is fuzzed under libFuzzer yet.

### Guard the growth edges
12. **The write path is the newest surface**: keep every new annotation kind behind C7
    restatements (done so far: W9–W15 rules each re-prove it); never add an in-place write;
    keep strict-reparse-before-write mandatory.
13. **Supply chain**: toolchain pinned (done); keep the no-dependencies policy for the core
    (Batteries enters only via the bib-lean pairing — keep it out of `Core/` proofs);
    reproducible builds and signed releases before distribution.
14. **Process discipline** (already policy, worth stating): never widen the grammar without
    extending the proofs; every spec deviation recorded; limits changes need a theorem
    re-check; proof patterns documented against the bus factor.

## Sources

[Plan.md](../Plan.md) §1–§5 (threat model, properties, architecture) ·
[progress.md](../progress.md) exit criteria (theorem names, measurements) ·
[comparison.md](comparison.md) and [safedocs-comparison.md](safedocs-comparison.md)
(project-by-project tables and references: Bogk & Schöpl 2014, Li et al. 2021, Caradoc,
SafeDocs/DaeDaLus PLDI 2024, EverParse/EverCBOR, pdf.js, MuPDF/pdfium, Dangerzone).
