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
The bib-lean integration (a loopback HTTP client) was removed on 2026-12-10 (task 17.10, out of
scope): the viewer opens no network connection.

### 2.2 Prove the rest

The core (`SafePdf/Core/`, `Spec/`) is pure Lean 4 — no `IO`, no `partial`, no `unsafe`,
no panics, no `sorry` — and the properties are machine-checked theorems, not goals:

| Property | Status today | Key evidence |
|---|---|---|
| S1 memory safety | holds | Lean type system; CI hygiene guard; axiom audit (`propext`/`Classical.choice`/`Quot.sound` only) |
| S2 totality on **any** input | **proven** | `loadChain_terminates` (no fuel); xref `/Prev` cycles, cyclic `/Length`, self-containing object streams, `/Kids` cycles all rejected with `Error.cycle` in < 0.01 ms (M2). Termination is Lean's acceptance of each definition (`loadChain_terminates` is a marker of it). The cycle-rejection theorems (`loadChain_cycle_rejected`, `openDoc_cycle_error`, `walk_shared_error`) are stated for the readers without the decode budget; the viewer runs their budgeted twins (`loadChainB`, `ofSession`), where rejection is by the same checks in the code and by tests, not by theorem (§5, proof gap 5) |
| S3 resource bounds | **proven**, per operation | decode output + work bounds (`decodeStreamB_size_le` for the budgeted decoder the viewer uses, `decodeStream_size_le` for the plain one; `flateDecodeW_steps_le`, which counts the Flate pass only, not the predictor pass after it), a decode budget threaded through the open, ops/page bounds; 74 decompression-bomb cases rejected with `limitExceeded` (M3). Each per-page API call starts a **fresh** budget, so repeated calls (concurrent renders, thumbnails) multiply it; since 12.3 the viewer's work in flight is reserved in one pool and a search shares one allowance, and the worker has OS memory/CPU fences; since 12.3b the live Tk photos have their own pool, Save and XFDF export reserve their output, a page image is capped at 10 Mpx and each worker request has one decode budget (§5 item 0c) |
| S4 no ambient authority | holds | the core's type contains no `IO` — compiler-checked |
| S5 unverified-code isolation | holds (vacuously strong) | no FFI decoders at all: even JPEG is pure Lean in `Quarantine/`, held to core hygiene rules — a source-code boundary, not a process one: everything runs in the viewer process (§5) |
| S6 unambiguity | **proven** | one winner per object id across incremental updates, newest-revision-wins (`Spec.Unambiguous`) — the *ambiguity* half of shadow attacks: it settles which revision we display; signatures and other viewers' precedence rules are out of scope. Proven for the reference lookup over the chain reader without the decode budget, not for the budgeted reader the viewer runs (§5, proof gap 5) |
| S7 local, visible failure | holds | structured `Error` values; page-local failure; `repaired` flag |
| S8 never modify in place | holds | explicit save emits `bytes ++ update` to a new file (or atomic temp+rename after the user confirms); the original bytes are a prefix |
| C2/C3/C6 text & geometry | **proven**, scoped | coordinate round-trips, glyph provenance; C6 (`pageText_glyphs`, stated for page content with annotations off) ties extracted glyphs to the same interpreter pass that renders — a *provenance* theorem: invisible text (`Tr 3`, OCR layers) is kept by default (`includeInvisible`), so search and copy can surface text not visible on the page |
| C5 spec ↔ implementation | **proven**, the object parser under a condition | lexer (`next_eq`: every input, every position), object parser (`parseObj_ok_iff`, round-trip `parseObject_print`), interpreter kernel (`step_iff_exec`) each proven ≡ their denotational spec. The interpreter theorem is about the operator kernel, not the page runner around it (§5 proof gap 7). The object parser's equivalence needs the whole rest of the buffer to tokenize, so it does not cover an object in a file with binary stream data after it (§5 proof gap 6) |
| C7 conservative writes | **proven**, per rule | `writeAnnots doc marks = bytes ++ update`; for the add-only writer the strict re-parse yields every original object unchanged (xref-entry *and* value level: `c7`, `c7Value'`); a rewritten page is the page at the edited index and keeps every entry except `/Annots` (`writeUpdate_page_kept`); edit/delete (`c7Update`, the writer the viewer's Save calls) supersedes objects by design, and the preserved prefix means a deleted note's text stays recoverable in the file (§4); validated by re-opening before anything is written |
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
  links are never auto-opened and are displayed as proven-printable ASCII). Every constant
  Tcl script and command the viewer defines passes the reference monitor's Tcl check (no
  `socket`, `open`, `exec`, `file` or `send` as a Tcl word: `#guard`s in `Menu`/`Viewer`,
  task 17.6), and as a belt the Tk shim deletes `exec`, `socket` and `send` right after Tk
  starts. `open` and `file` stay, because Tk's own file dialog uses them.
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
   passes none (`inheritEnv := false`), so `$HOME` and any credential of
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
* The GUI process itself (Tk, the C shim, clipboard, saves) is not
  sandboxed (item 7 below), and until task 12.2c the Tk viewer still renders in-process.
* Running the worker inside an already sandboxed app (e.g. a future App-Sandboxed macOS
  shell) may make `sandbox_init` fail; the worker then refuses to serve (task 11.x decides).

### 2.5 Evidence beyond the proofs

Proofs show we meet *our* spec; testing ties the spec to the world (§7): differential
testing against qpdf (71,854/71,854 objects, 2,450/2,450 pages agree), MuPDF and pdftotext
(text similarity 0.9949; 5.7 M glyph positions within tolerance), pixel diffs, continuous
fuzzing (no panics — as the totality proofs predict), the adversarial suite (Bogk cycles,
bombs, hostile names), a corpus dashboard where regressions block merge, and CI that greps
the core for forbidden constructs and audits axioms on every build.
For the unverified layers (C shims, Swift, the linked runtime, the bundle) CI runs
`scripts/capability-scan.py` (task 17.7): our objects and call sites in the built `viewer`,
`worker` and `SafePdf.app` may reference no camera, microphone or network API, no such
library or framework may be linked, and no plist may carry a camera/microphone usage key or
a device/network entitlement.

### 2.6 Capability guarantees: camera, microphone, network, files (Phase 17)

The shipped Lean executables (`viewer`, `worker`, `inspect`) are written over an effect
type whose values are data. `SafePdf.Shell.Effect` defines `Capability`, the operation
signature `Op` (one constructor per primitive the programs may perform), the deep monad
`App`, and a pure **reference monitor** `Policy.check`. Each executable's `main` is
`Run.run backend cfg program`. The interpreter `SafePdf.Shell.Run` matches on `Op`, runs
`Policy.check` before every operation, and maps each allowed operation to one `IO`
primitive. The model semantics `App.Reach` applies the same check, so the theorems below
hold **for every `App` program**, whatever the event order or Tk callback nesting, and
therefore for ours. Each claim is labelled with the level at which it holds.

| Claim | Level | Where |
|---|---|---|
| No operation is labelled as a camera, microphone or network operation: `Capability` has `.camera`, `.microphone` and `.network`, and the label table `Op.cap` maps no `Op` to them. This is a marker of the design, not a proof about behaviour: the labels are written by hand, and neither the monitor nor the interpreter reads them. What each operation does rests on the hand-reviewed interpreter and the two scans below; for the `tcl` and `tclScript` operations (labelled `ui`) it rests on the Tcl word check and the deletion of Tcl's `socket` | **Proven** (labels only); behaviour: reviewed + CI-enforced | `no_camera`, `no_microphone`, `no_network` (`∀ o : Op α, o.cap ≠ …`) and the trace forms `no_*_trace` |
| Every file operation in every reachable trace is justified by an earlier grant. A read needs a grant minted by the open or save dialog, a confirmation or a command-line grant, or is a startup-font read before startup ends. A write needs a writable grant (save dialog, overwrite confirmation, inspector output) or names a file directly inside an inspector output folder. A metadata query names a granted path, a resolved name returned earlier, or the folder of one. A command-line grant names only a command-line argument (or the part after `=` in one) or a value an earlier `getEnv` of an inspector output variable returned, and only the inspector's monitor configuration allows a writable one | **Proven** | `fs_ops_user_justified`, `cliGrant_named` |
| There is no delete: the only file operations are read, write, create-folder, query and the startup font read. An atomic save's temp file is created, renamed and cleaned up inside the one write primitive | **Proven** | `fs_ops_covered` |
| The files-touched list is complete. The monitor's log equals the trace's file projection (operations are logged when issued, so failed attempts appear), and the Tk panel's rows are formatted from that log; that Tk displays them is shell code | **Proven** (log, row formatting) | `filesTouched_eq_fsOps`, `filesTouched_log_unchanged`, `Menu.panel_eq_fsOps` |
| No Tcl command the Lean side emits contains `socket`, `open`, `exec`, `file` or `send` as a word, and none uses a numeric escape to spell one. Every constant script the viewer defines passes this check by `#guard` | **Proven** (stream); `#guard` (scripts) | `tclStream_safe`, `tcl_words_checked`; `Menu.scriptPasses` |
| The worker's serve loop, for every input, issues only stdin/stdout/stderr, clock and lifecycle operations. Before confinement it reads fonts, applies its fences and confines itself | **Proven** | `worker_ops_stdio_only`, `Startup.worker_program_ops` |
| The only process the shipped code can start is our own worker binary. Its path is fixed by the interpreter, not taken as an argument | **Proven** (no other spawn `Op`) + interpreter | `Op.workerSpawn`; `Run.lean` |
| No shipped Lean code performs raw effectful IO outside the interpreter modules `SafePdf.Shell.Run*`. This covers the file system, processes, environment, stdio, clock, randomness, sockets and every `@[extern]` | **CI-enforced** | `scripts/capscan.lean`, run by `scripts/check-hygiene.sh`; the allowlist is empty; planted violations fail it |
| Our objects and call sites in the built `viewer`, `worker` and `SafePdf.app` reference no camera, microphone or network API. No such framework is linked. No plist carries a camera/microphone usage key or a device/network entitlement | **CI-enforced** | `scripts/capability-scan.py` (§2.5) |
| Tk's own `exec`, `socket` and `send` commands are deleted before any Lean-emitted Tcl runs | **Belt** (runtime) | `safepdf_tk_init` in `c/tk_shim.c`; smoke case 1l |
| A compromised worker cannot open files or reach the network | **Kernel-contained** | §2.4 (seatbelt / seccomp) |
| The macOS app's Files Touched window lists what the Swift shell opened, saved, exported and imported | **CI-enforced** (Swift-side log, not proven) | `macos/App/FilesTouched.swift`, the app selftest |

**What stays trusted, said plainly.**
* The interpreter. `Run.lean` (≈360 lines) and its backends `Run/Tk.lean`,
  `Run/Worker.lean`, `Run/Read.lean` and `Run/Fonts.lean` (≈340 lines together) are the
  audited residue. One `match` arm per `Op` performs the primitive it names, after the
  monitor allows it.
* Tcl/Tk. Tk's file dialog uses Tcl's own `file`/`glob`/`open` internally, which is why
  only `exec`, `socket` and `send` are deleted. Tk 9's start-up on X11 runs `exec ps`/`xrdb`
  before the deletion.
* AppKit, Swift and the OS. The macOS app's own file access is Swift code, covered by the
  binary scan and the Files Touched log, not by a proof.
* The Lean runtime and compiler (§4).

**Honest exceptions, named in the statements.**
* Startup font reads: the viewer and inspector before the first event, the worker before
  confinement.
* The worker's font read lives in the worker's own monitor, so the viewer's panel does not
  list it.
* The bytes the Swift shell hands to the C API.
* `randomBytes` reads `/dev/urandom` inside its primitive.
* A data word that is exactly a forbidden Tcl word as a plain widget argument is refused
  rather than sent, and the viewer shows the refusal. Document text does not hit this in
  practice: titles and copied text go through Tcl variables, and outline titles are sent with
  a trailing line break (so an outline entry titled `open` is shown).

**Removed for these claims.**
* The bib-lean loopback client (2026-12-10), so `no_network` has no exception.
* The smoke, drive and screenshot hooks, which now live only in the test executable
  `viewer-test`. The shipped `viewer` binary contains none of their strings (smoke case
  "17.4a shipped viewer").

**Cost (17.11, measured 2026-12-10 on one machine, base `d963f97` = main vs the phase tip,
five alternating rounds).**
* Viewer time-to-display median: 16.67 ms → 16.61 ms.
* Open median: 31.4 → 30.5 ms.
* 60 inspector runs (raster + text): 865 → 871 ms. The raster outputs are byte-identical.
* `lake exe tests`: 76.2 s → 76.4 s, with three more suites.
* Peak viewer RSS: 77.8 → 82.5 MiB. The deep effect layer costs no measurable time; the
  memory difference is about 5 MiB.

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
   (no IO by type), but the viewer process — Tk, the C shim, clipboard, saves —
   does, which is why process isolation composes with our approach (§5).

What no other project provides: machine-checked termination of full xref resolution,
proven decompression-bomb rejection, proven unambiguity across revisions, same-pass text
provenance (C6), a repair path proven total and bounded that never overrides a strict parse
— and an *annotation writer* with machine-checked conservativity theorems (C7).

## 4. Residual trust (what a honest attacker model still includes)

* **The Lean kernel and compiler.** Theorems are checked by Lean's kernel (small, but
  trusted); the Lean→C compiler and runtime are entirely unverified — a miscompilation
  could break a "proven" property at runtime.
* **The capability interpreter** (§2.6): `SafePdf.Shell.Run` and its backends perform each
  monitor-approved operation with one `IO` primitive. They are audited, not proven, and the
  capability theorems are about the model they implement.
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
    image processing in a child process the GUI can kill; broker file, clipboard and save
    access in the GUI; keep the GUI's credentials out of the child. *Status:* the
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
5. **The budgeted readers at the default limits** — the cycle-rejection and
   newest-revision-wins theorems (`loadChain_cycle_rejected`, `openDoc_cycle_error`,
   `walk_shared_error`, `resolveEntry_eq_some_iff`) are stated for the readers without the
   decode budget. The viewer runs the budgeted twins (`loadChainB`, `ofSession`), which make
   the same checks in the same order. The bridges between the two do not apply at the default
   limits: `loadChainB_eq` needs `maxRevisions · decodeAllowance` of budget (about 9 TiB)
   and `ofSession_eq` needs one `decodeAllowance` (about 2.25 GiB) left at the end, against a
   total of 1 GiB. So on the viewer's path these properties rest on the code and on the
   adversarial fixtures. Closing the gap needs a one-way bridge (a budgeted success is the
   unbudgeted result), which in turn needs, for each byte filter, that lowering the output
   cap never changes a successful result.
6. **Object-parser equivalence at file offsets** — `parseObj_ok_iff` relates the fast object
   reader to the reference grammar only when everything from the object's start to the end
   of the buffer tokenizes (`LexFrom`). The viewer reads an object at an offset in the whole
   file, and binary stream data later in the file rarely tokenizes, so for most objects of a
   real file the theorem does not apply; it does apply inside a decoded object stream. On
   the viewer's path the equivalence therefore rests on the code and on the differential
   tests. Closing the gap needs a statement that asks only for the tokens up to just past the
   object (the `n g R` lookahead included) to tokenize; the prefix-stability lemmas
   (`Spec.PrefixStable.parseObj_ext`) are a starting point.
7. **The page runner** — `step_iff_exec` relates the operator kernel (`Interp.exec`) to the
   formal rule. Pages run through `Content.Run.stepR`, which calls the kernel for 61 of the
   71 operators and handles ten itself (`Do`, `gs`, `Tf`, `CS`, `cs`, `SC`, `SCN`, `sc`,
   `scn`, `BDC`); it also expands forms, stops at the operator cap, drops items hidden by
   optional content and adds pattern information to items. No theorem ties `stepR` to the
   kernel. A first step is a bridge for the 61 operators (same `core`, `stack` and `pending`
   as `exec`); the ten, form expansion and the cap need rules of their own.
8. **Render size and orientation** — `renderPage_size` gives the buffer length from the
   image's own width and height, not what they are; the coordinate round trips do not fix
   which way a rotation turns; `toScreen_eq` holds by definition and does not mention the
   renderer. Missing: that a rendered page has the size `Clip.pageSize` of its CropBox at
   that zoom and rotation, stated on `renderDocPage` (the call the viewer makes); and a
   listed form of the corner lemmas `Geom.toScreen_corner_r0` … `r270`, which are proved and
   do fix the orientation.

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
    (no Batteries — keep it out of `Core/` proofs);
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
