# safe-pdf — the safety account

What safe-pdf does for safety, how that compares with other projects attacking the same
problem, and what would raise the degree of safety further. Status date: 2026-12-05 —
milestones **M0–M12 met their recorded exit criteria** — a mix of machine-checked proofs and
measurements (see [progress.md](../progress.md) for which is which); Phase 13 (Hardening II,
milestone M13) is in progress.
Companion documents: [comparison.md](comparison.md) (the full side-by-side tables against
other projects) and [safedocs-comparison.md](safedocs-comparison.md) (the SafeDocs/DaeDaLus
deep dive). Revised 2026-11-23 to incorporate corrections from an independent security
review of commit `1c7927a`; revised 2026-12-05 (task 13.21) to say, for S1–S5, what is
proven, what CI enforces and what is only measured, after the Phase 13 check of the S1 and S3
arguments against the compiled binary; revised 2026-12-11 (task 14.14) for signature
verification (Phase 14, in progress: [signatures.md](signatures.md)).

Words used below: **proven** — a Lean theorem states it; **enforced** — a CI check fails
the build when it does not hold; **measured** — a test or benchmark shows it on the inputs it
ran, nothing more; **contained** — an OS mechanism outside Lean (a process boundary, a
deadline, a memory fence) limits the damage when it fails.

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
no panics, no `sorry` — and the properties below are machine-checked theorems where the table
says **proven**; the paragraphs after it separate what is proven from what CI enforces and
what is only measured:

| Property | Status today | Key evidence |
|---|---|---|
| S1 memory safety | holds in Lean's model; premises **enforced** | Lean's safe fragment with proof-carrying indexing; the environment scan of the strict modules (task 13.9) on every build; the Lean→C toolchain exercised by the assertions build (13.10), our C by sanitizers (13.11) |
| S2 totality on **any** input | **proven**; no `partial` **enforced** | `loadChain_terminates` (no fuel); xref `/Prev` cycles, cyclic `/Length`, self-containing object streams, `/Kids` cycles all rejected with `Error.cycle` in < 0.01 ms (M2); the environment scan finds no `partial` definition, derived ones included (13.8, 13.9) |
| S3 resource bounds | **proven** on modelled steps and bytes, per operation; wall-clock time **measured** and **contained** | decode output and work bounds (`decodeStream_size_le`, `flateDecodeW_steps_le`), a decode budget per call, ops/page bounds, the render work allowance (`renderItemsCountedAt_steps_le_limit`, 13.4b); 74 decompression-bomb cases rejected with `limitExceeded` (M3); time: the scaling suite, the adversarial time budgets and long-input fuzzing (measured), the worker's deadline and fences (contained); budgets per user operation: §5 item 0c |
| S4 no ambient authority | holds; **enforced** | the core's type contains no `IO` — compiler-checked; the environment scan rejects `IO`, `BaseIO`, `EIO` and `ST` in the type of every strict constant (one listed exception, `Api.openFile`) |
| S5 unverified-code isolation | holds | no FFI decoders at all (JPEG and CCITT are pure Lean in `Quarantine/`, held to the core's rules; JPEG 2000 is the pinned pure-Lean dependency); since Phase 12 also a process boundary: the viewers' document work runs in the confined worker (§2.4), and since tasks 13.14–13.16 the release GUI processes do not reach the parser, interpreter, rasterizer or writer (the reach guard; exceptions in §4); the GUI process itself is not sandboxed (§5 item 7) |
| S6 unambiguity | **proven** | one winner per object id across incremental updates, newest-revision-wins (`Spec.Unambiguous`) — the *ambiguity* half of shadow attacks: it settles which revision we display; other viewers' precedence rules are out of scope; what a signature covers is the next row |
| Signature verification (Phase 14, M14 not yet checked) | **proven** for structure and verdict logic; crypto primitives **tested** (vectors); trust **differential-tested** | coverage theorems (1) and (2): a valid ByteRange covers revisions 0..i, and an object is listed as changed after signing iff its value differs between the signed and the displayed document (`verifyCoverage_sound`, `sigCoverage_spec`, `getObject_unchanged`); trailer changes and undisplayed bytes reported (`reach_iff`, `trailingBytes_eq_zero_iff`); "valid" implies every check passed and a trusted chain over the given anchors and time (`verifySignatures_valid`, `verifySignatures_whole`, `buildChain_trusted`); DER ≡ spec (`parseIn_spec`, `decode_encode`); anchors and time are data (S4); revocation never checked and always said; RSA/ECDSA/SHA-1 by CAVP, Wycheproof and NIST vectors; 60/60 adversarial signature files as expected; 0 unexplained disagreements with `pdfsig`/OpenSSL/NSS on generated files (no signed corpus file yet) — [signatures.md](signatures.md) |
| S7 local, visible failure | holds | structured `Error` values; page-local failure; `repaired` flag |
| S8 never modify in place | holds | explicit save emits `bytes ++ update` to a new file (or atomic temp+rename after the user confirms); the original bytes are a prefix |
| C2/C3/C6 text & geometry | **proven**, scoped | coordinate round-trips, glyph provenance; C6 (`pageText_glyphs`, stated for page content with annotations off) ties extracted glyphs to the same interpreter pass that renders — a *provenance* theorem: invisible text (`Tr 3`, OCR layers) is kept by default (`includeInvisible`), so search and copy can surface text not visible on the page |
| C5 spec ↔ implementation | **proven** | lexer, object parser (round-trip `parseObject_print`), interpreter (`step_iff_exec`) each proven ≡ their denotational spec |
| C7 conservative writes | **proven**, per rule | `writeAnnots doc marks = bytes ++ update`; for the add-only writer the strict re-parse yields every original object unchanged (xref-entry *and* value level: `c7`, `c7Value'`); edit/delete (`c7Update`) supersedes objects by design, and the preserved prefix means a deleted note's text stays recoverable in the file (§4); validated by re-opening before anything is written |
| Raster faithfulness | tested, not proven (by design) | pixel differential vs MuPDF: 2,435/2,450 corpus pages within threshold (99.39%, M7) |

The figures for the guard below come from `scripts/check-hygiene.sh` and
`scripts/test-hygiene.sh` run on `8e3b0d5` (the phase tip this revision starts from); every
other figure is the one the ledger or the named document records.

**S1, memory safety.**
* *The argument.* Lean code outside `unsafe` cannot forge a pointer or free memory itself;
  the runtime counts references. What is left is reading out of range, which Lean code can do
  only through run-time indexing that panics (`xs[i]!`, `get!`), or through an escape hatch
  that leaves the safe fragment: `unsafe`, `@[extern]` (a C body), `@[implemented_by]` (a
  different compiled body), `partial` (an opaque constant whose body is never checked), extra
  `axiom`s, `native_decide` / `decide +native`, `debug.skipKernelTC`. In the strict modules
  every indexed access `xs[i]` carries a proof that `i` is in range, and the compiled code does
  the unchecked access that proof justifies: the proof stands in for the run-time check.
* *Enforced* (`scripts/check-hygiene.sh`, CI on every build). The source scan forbids those
  constructs in the strict files. The **environment scan** (`scripts/envscan.lean`, task 13.9)
  loads the built modules and checks every constant of the 96 strict modules (`Core/`, `Spec/`,
  `Repair`, `Api`, `Quarantine/`, `Shell/Worker/Protocol.lean`) — definitions as well as
  theorems, since a bounds proof inside a definition is what replaces the check: axioms within
  `propext`, `Classical.choice`, `Quot.sound`; no axiom declaration; no `@[extern]`; no
  `@[implemented_by]` and no `unsafe` beyond the compiler-generated `T.ctorIdx._impl`; no
  `partial`. On `8e3b0d5`: 18,142 definitions, 13,579 theorems, 110 `ctorIdx._impl`, 515
  `_unsafe_rec` twins of terminating definitions (how well-founded recursion compiles), 0
  `partial`; `#print axioms` checks the 1,770 theorems listed in `scripts/axioms.lean`. The
  guard's self-test (`scripts/test-hygiene.sh`, CI) plants one violation per fixture and
  passes only when each planted violation fails the guard and the clean trees pass (26 of 26
  on `8e3b0d5`).
* *What the scan does not see.* The clip cache calls Lean core's `withPtrEq` (task 13.4c),
  whose fast path is an `@[implemented_by]` pointer comparison inside Lean core, not in our
  modules, so the scan passes it. It is sound (pointer-equal values are equal), but it is the
  first reliance of the strict modules on a core `implemented_by` beyond the generated ones;
  the human can still veto it (the ledger's Blocked list; the fallback is plain `decide`). The
  pinned `jpeg2000` dependency is held to the same rules by its own guard, not by ours.
* *Exercised, not proven: the compiler and the runtime.* Lake's release build compiles out
  `lean.h`'s array bounds assertions (`-DNDEBUG`). The **assertions build**
  (`scripts/asserts.sh`, CI job `asserts`, task 13.10) compiles the generated C of safe-pdf and
  `jpeg2000` with them on and runs every suite, the fuzz smoke and a capped long profile, the
  adversarial files and the pinned corpus through it; a rig makes an out-of-range
  proof-carrying read and must abort. A failed assertion aborts without reading stdin (task
  13.62: the runtime's handler used to ask "(C)ontinue/(A)bort" on the worker's request pipe).
  Only the generated C and the inline runtime functions are covered; the prebuilt runtime
  library stays a release build. The hand-written C (`c/*.c`, the macOS glue) runs under ASan
  and UBSan (CI job `sanitizers` and a macOS step, task 13.11), which see `malloc`'d memory but
  not the Lean heap ([sanitizers.md](sanitizers.md)). The compiled-vs-interpreted differential
  and the lean4lean re-check are §5 items 6 and 5.

**S2, totality.** *Proven:* every core function is accepted by Lean's termination checker
on every input, with the measures of Plan.md §5.2, and the xref walk terminates without fuel
(`loadChain_terminates`). *Enforced:* no `partial` on the built environment. The source grep
had missed two `partial` functions that `deriving Repr` generated in the core
(`instReprPdfObject.repr`, `instReprOrder.repr`); they are now total, hand-written instances
(task 13.8). Totality says nothing about how long a call takes: that is S3.

**S3, resource bounds.**
* *Proven*, per operation and relative to `Limits`: bounds on **modelled steps and bytes** —
  decoded bytes per stream (256 MiB) and per call (1 GiB), Flate and LZW work, the revision
  walk (`loadChainB_cost`), operators per page, nesting depths, image area, and since task 13.4b
  the **render work allowance**: the counted steps of one page render (fills and clip masks;
  stroke outlines and stroked text since 13.46, 13.51 and 13.54) are at most
  `max 2^20 (128 · W · H)` for a `W × H` page plus one inner unit
  (`renderItemsCountedAt_steps_le_limit`, `renderItem_steps_le_room`,
  `fillEdgesCounted_steps_le`); past it the render ends in `limitExceeded .renderWork` with the
  pixels so far, marked incomplete. Bytes held: the document's object-stream cache
  (`Doc.objs_held_le`, 64 MiB), one call's window (`Doc.withWindow_held_le`,
  `Doc.withWindow_decodes`), the repair scan's object-stream decodes (`r6Raw_decoded`,
  `Open.repairOpen_decodes`, 64 MiB), a stroke's outline edges (`strokeDPathC_held_le'`).
  Number, keyword and name tokens are at most 255 bytes (tasks 13.61, 13.64), so every
  `10 ^ scale` on a lexed number is bounded. Each per-page API call starts a **fresh** decode
  budget, so repeated calls (concurrent renders, thumbnails) multiply it; the viewer's
  per-operation budgets are §5 item 0c.
* *Measured.* Wall-clock time and memory of the compiled code are outside the model: a step a
  theorem counts can still copy an array or build a bignum. The Phase 13 check found a single
  path of n segments costing n² (100,000 `l` operators: 7.1 s from a 1.4 KB file) and an
  n-key dictionary costing n² (40,000 keys: 15 s), both inside the default limits. Now:
  * the **scaling suite** (`Tests/Scaling.lean`, every build) times each accumulating
    structure at n and 2n (minimum of three runs, n calibrated so that t(n) ≥ 30 ms) and fails
    when t(2n) > 3 × t(n); every super-linear path it or the long fuzz profile found became a
    task of its own (ledger rows from 13.22 on) and is fixed, and no probe carries a `known`
    tag. A ratio cannot catch a
    constant-factor regression, so one probe bounds a cost per character (`save-long-text`,
    30 µs, task 13.c4);
  * the **adversarial suite** has long-structure files — a 1M-segment path, a 100,000-key
    catalog, 2,000 stacked clips, long solid, dashed and pattern strokes, a long stroked text
    run, a 4 MB number token, 30,000 resource lookups, over-share object streams — each with a
    time budget per view of max(2 s, 4 × measured), at most 6 s; the suite takes 32 s (task
    13.38, `Tests/adversarial/README.md`);
  * **long-input fuzzing** (tasks 13.6, 13.7): eight targets (parser, content, filters, fonts,
    repair, XFDF, worker protocol, writer) on inputs up to 4 MiB, every call held to a linear
    budget (a fixed part plus a rate per KiB), a call over it fails the run; in the recorded
    long run the worst call used 46 % of its budget ([oss-fuzz.md](oss-fuzz.md));
  * memory on the largest legitimate tokens: a 64 MiB keyword or name 1.7–7.0 GB → about
    204 MB (13.64); a 64 MiB literal string in a page dictionary 1.67 GB → 206 MB with
    `ByteArray` payloads (13.67b, [string-payloads.md](string-payloads.md)), shown in a content
    stream 1.73 GB → 270 MB (13.67c), as a 64 MiB `/ActualText` 4.94 GB / 21.6 s → 272 MB /
    0.26 s (13.69);
  * the render allowance's default: 0 of the 2,450 corpus pages hit it at 72 or 144 dpi; the
    heaviest page counts 29.08M steps at 72 dpi, 2.13 × below the allowance
    ([render-work-calibration.md](render-work-calibration.md)).
* *Contained.* In the viewers every document request runs in the worker under a 20 s
  deadline, a per-request `RLIMIT_CPU` and a memory watchdog (§2.4). A library user of
  `SafePdf.Api` has the theorems and the measurements, not the deadline.

**S5, isolation.** *Proven:* the worker protocol's codec — round trips
(`request_roundtrip`, `response_roundtrip`), framing (`decodeFrame_tooLong`,
`frame_bounded`) and size caps; `Shell/Worker/Protocol.lean` is a strict module, since the GUI
decodes what a compromised worker might send (a decimal with a scale above 65,536 is refused
since 13.59). *Enforced:* the **reach guard** (`scripts/envscan.lean --reach`, task 13.16)
walks the compiled call graph from the release Tk viewer's `main` and from every `@[export]`
of the macOS C API and fails on any path to the parser, interpreter, renderers, writer or
`Api.openBytes`; on `8e3b0d5`: 5,848 definitions reachable from the Tk viewer, 3,889 from the
C API, no target reached except through the exceptions listed in §4. *Tested:* the confinement
(`scripts/worker-confinement-test.sh`, on macOS and Linux CI and in the sanitizer build) and
the stalled open and save (viewer and macOS smoke cases: the window stays responsive, the
deadline ends the wait with a message, the next file opens). *Contained and trusted:* the OS
sandbox itself (§4). *Not isolated:* the GUI process (§5 item 7).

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
   * **Linux** (written on macOS in 12.2b; run and fixed on Linux CI by task 12.c1; the
     `worker-confinement` suite checks it there since): `PR_SET_NO_NEW_PRIVS`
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
  sandboxed (item 7 below). Since 12.2c/12.2d it no longer renders, extracts text or
  resolves links in-process (when the worker runs); until Phase 13 it still **parsed the
  document itself** for the facts it needs at open, at Save and for previews. Since tasks
  13.14a, 13.14b, 13.15 and 13.16 the release builds of both shells parse, interpret, render
  and write nothing in their own process, apart from the exceptions in §4. The inventory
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
    outline is asynchronous. ~~`Save.preview` on
    every edit of a saved mark (a strict reparse), `Save.build` with its strict reopen and
    read-back (145 + 87 ms on the wide catalog), on a parse of the read bytes made on first use
    (`Viewer.localDoc`)~~ — **done (task 13.14b)**: Save and Save As… take the update from the document worker's `saveBuild`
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
    it). ~~Still on the main thread: the Swift app calls the (now bounded) blocking open and Save
    from `@MainActor` code, so a stalled worker freezes the window up to the deadline~~ —
    **done (task 13.49)**: the app opens through `safepdf_doc_open_file_async` and builds a save
    on its own serial queue (`macos` CI job: stalled open, `saveBuild` and `strictCheck`, longest
    main-thread block 181 ms).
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
  Implemented by tasks 13.13–13.16, all done: 13.13a/b (the requests), 13.14a (the Tk open,
  outline, hover and the fallback switch), 13.14b (the Tk Save and preview), 13.15
  (the macOS shell's Lean side), 13.49 (its Swift open and Save off the main thread) and 13.16
  (the reach guard, below).

  **The reach guard is done (task 13.16)**: `scripts/envscan.lean --reach`, run by
  `scripts/check-hygiene.sh` (about 0.6 s of its run; the whole guard about 5.5 s). It walks the
  call graph of the compiled definitions (the constants in definition values, plus
  `@[implemented_by]` targets, `_unsafe_rec` twins and `@[csimp]` replacements; not theorems or
  types) from the release Tk viewer's `main` (`apps/SafePdfViewer.lean`) and from every `@[export]` of the macOS C API's modules and their imports (plus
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

Proofs show we meet *our* spec; testing ties the spec to the world (Plan.md §7): differential
testing against qpdf (71,854/71,854 objects, 2,450/2,450 pages agree), MuPDF and pdftotext
(text similarity 0.9949; 5.7 M glyph positions within tolerance), pixel diffs, fuzzing in CI
(eight targets, short and long inputs under linear time budgets; no panics — as
the totality proofs predict), the adversarial suite (Bogk cycles, bombs, hostile names,
long-structure files with time budgets), the scaling suite, the assertions build, sanitizers
on our C, a corpus dashboard where regressions block merge, and CI that scans the source and
the built environment of the strict modules, audits axioms and checks the GUI's reach on
every build. All of it is self-run: there is no corpus of in-the-wild exploit samples and no
external review yet (§5 items 9, 11).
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
| No operation uses the camera, the microphone or the network: `Capability` has `.camera`, `.microphone` and `.network`, and no `Op` maps to them | **Proven** | `no_camera`, `no_microphone`, `no_network` (`∀ o : Op α, o.cap ≠ …`) and the trace forms `no_*_trace` |
| Every file operation in every reachable trace is justified by an earlier grant. A read needs a grant minted by the open or save dialog, a confirmation or a command-line grant, or is a startup-font read before startup ends. A write needs a writable grant (save dialog, overwrite confirmation, inspector output) or names a file directly inside an inspector output folder. A metadata query names a granted path, a resolved name returned earlier, or the folder of one. A command-line grant names only a command-line argument (or the part after `=` in one) or a value an earlier `getEnv` of an inspector output variable returned, and only the inspector's monitor configuration allows a writable one | **Proven** | `fs_ops_user_justified`, `cliGrant_named` |
| There is no delete: the only file operations are read, write, create-folder, query and the startup font read. An atomic save's temp file is created, renamed and cleaned up inside the one write primitive | **Proven** | `fs_ops_covered` |
| The files-touched list is complete. The monitor's log equals the trace's file projection (operations are logged when issued, so failed attempts appear), and the Tk panel's rows are formatted from that log; that Tk displays them is shell code | **Proven** (log, row formatting) | `filesTouched_eq_fsOps`, `filesTouched_log_unchanged`, `Menu.panel_eq_fsOps` |
| No Tcl command the Lean side emits contains `socket`, `open`, `exec`, `file` or `send` as a word, and none uses a numeric escape to spell one. Every constant script the viewer defines passes this check by `#guard` | **Proven** (stream); `#guard` (scripts) | `tclStream_safe`, `tcl_words_checked`; `Menu.scriptPasses` |
| The worker's serve loop, for every input, issues only stdin/stdout/stderr, clock and lifecycle operations. Before confinement it reads fonts, applies its fences and confines itself | **Proven** | `worker_ops_stdio_only`, `Startup.worker_program_ops` |
| The only process the shipped code can start is our own worker binary. Its path is fixed by the interpreter, not taken as an argument | **Proven** (no other spawn `Op`) + interpreter | `Op.workerSpawn`; `Run.lean` |
| No shipped Lean code performs raw effectful IO outside the interpreter modules `SafePdf.Shell.Run*`. This covers the file system, processes, environment, stdio, clock, randomness, sockets and every `@[extern]` | **CI-enforced** | `scripts/envscan.lean --caps`, run by `scripts/check-hygiene.sh`; the allowlist is empty; planted violations fail it |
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
— and an *annotation writer* with machine-checked conservativity theorems (C7). For signed
documents, what a signature covers is a theorem (Phase 14): the objects and trailer entries
that differ between the signed and the displayed document are listed exactly, so the
wrapping, incremental-saving and shadow attacks that fooled other readers show as "changed
after signing" or "invalid" ([signatures.md](signatures.md)).

## 4. Residual trust (what a honest attacker model still includes)

* **The Lean kernel and compiler.** Theorems are checked by Lean's kernel (small, but
  trusted; re-checked by lean4lean, §5 item 5); the Lean→C compiler and runtime are
  unverified — a miscompilation could break a "proven" property at runtime. They are
  exercised, not proven: the compiled-vs-interpreted differential (§5 item 6) and the
  assertions build (§2.2, S1), which covers the generated C and the inline runtime functions
  but not the prebuilt runtime library. The strict core also relies on Lean core's `withPtrEq`
  (an `@[implemented_by]` inside Lean core; §2.2, S1).
* **The capability interpreter** (§2.6): `SafePdf.Shell.Run` and its backends perform each
  monitor-approved operation with one `IO` primitive. They are audited, not proven, and the
  capability theorems are about the model they implement.
* **The C shim and Tk.** `c/tk_shim.c` and the Tcl/Tk libraries are C in the shell process.
  They never parse document bytes, but they share the address space with everything else.
  Our C runs under ASan and UBSan in CI and is built with hardening flags (task 13.11); the
  sanitizers do not see the Lean heap, and Tcl/Tk is not instrumented.
* **The OS sandboxes.** The worker's confinement (§2.4) trusts the macOS seatbelt (a
  deprecated, undocumented profile language) and Linux seccomp, plus the small
  `c/worker_sandbox.c` that installs them; both are exercised by the confinement test on
  macOS and on Linux CI.
* **What the GUI processes still do with document-derived data** (Decision 13.12, reach guard
  exceptions of 13.16, printed by the scan with their reasons): the capped file read and the
  bytes it holds; the `bytes ++ update` assembly of a save (a `ByteArray` append; the C7 prefix
  holds by construction); the disk-state compare and the atomic rename; the IV seed; XFDF
  parsing and writing (XFDF bytes, not the PDF, under `Xfdf.Limits`); decoding worker answers
  with the proven protocol codec; layout arithmetic on numbers the worker supplied. Three
  exceptions are test or development code: the release Tk viewer keeps smoke-test comparisons
  (`Viewer.SmokeLocal.*`) that parse and render **in the viewer process when
  `SAFEPDF_VIEWER_SMOKE` is set** — a test hook no document can trigger, but a release binary
  started with that variable is not covered by the boundary; the macOS archive keeps the
  test-only export `safepdf_test_render_sync`, which the app never names (the scan checks
  `macos/App`); and the development build `viewer-dev` keeps the in-process fallback (always
  said on its status line). "No in-process fallback in release builds" awaits the human's
  confirmation (ledger, Blocked list).
* **Our spec of ISO 32000.** Proofs are against our reading of a loose spec; differential
  testing and `deviations-from-spec.md` are the mitigation, not a proof.
* **Floats in the rasterizer.** The ℚ model is the proven reference; the compiled float
  path is tested (by design).
* **Crypto primitives** (RC4, AES, MD5/SHA-2; for signatures SHA-1, RSA PKCS#1 v1.5/PSS,
  ECDSA P-256/P-384): tested against published vectors, not proven (RSA's modular
  exponentiation is proven, `powMod_eq`; the ECDSA group law is not).
  Since task 12.4 every encrypted save gets a fresh IV seed of OS randomness from the GUI
  (the pure writer derives each IV from it; the worker never chooses it, and refuses an
  encrypted save whose seed is shorter than 32 bytes, task 13.13b); RC4 files are still
  written with RC4, with a note.
* **Invisible text is text**: extraction keeps invisible runs (OCR layers) by default; a
  search hit can have valid provenance yet be invisible on the rendered page.
* **Deleted annotations persist**: the C7 byte prefix means prior revisions — a removed
  note's text included — stay recoverable in the saved file.
* **Limits configuration**: the S3 theorems are relative to `Limits`; absurd limits would
  weaken them (defaults are measured, e.g. 256 MiB per decoded stream and 1 GiB per call; the
  render work allowance is calibrated on papers and reports, not maps or CAD drawings).
* **Signature trust is the user's anchors.** No trust list is bundled (AATL/EUTL is the
  human's open decision) and no system store is read, so without anchors every signature reads
  "signer not trusted"; revocation, timestamps and name constraints are not checked
  ([signatures.md](signatures.md) §Out of scope). The signature differential runs on
  generated files only: the corpus has no signed form field yet.
* **Process**: one project's self-run tests; no independent red team or audit yet.

### Known limits (measured or recorded, not closed)

What the ledger records as still open after Phase 13's fixes; each is linear or bounded, but
none is proven small:

* **Wall-clock time is not a theorem.** The scaling suite catches super-linear growth only in
  the structures it probes, and the adversarial budgets only on their files; a slow constant
  factor shows only where a probe measures it per unit (`save-long-text`). Inside the render
  work allowance a page can still be slow: a long stroke that stays within the allowance (up
  to about 62,000 segments at 72 dpi, Decision 13.46) is as slow as before; a long dashed path became slower when its
  memory was cut (1.03 → 1.39 s, 459 → 219 MB, task 13.58).
* **Render allowance headroom.** Charging stroke fills (13.46) brought the heaviest corpus page
  to 2.13 × below the default allowance at 72 dpi (from 4.06 ×); a heavier real page would be
  drawn partly in the viewers (`Api.renderPage` answers `limitExceeded .renderWork`).
* **Long shown strings.** A long string shown with a font still costs about 700 bytes per glyph
  plus its code list (the text output itself; task 13.69), and a page holds its content stream
  about three times (input, stream data, decoded content; 13.67c) — linear.
* **Object-stream containers over their share.** On the viewer paths a file's N containers
  share one call's decode budget (task 13.57); with many containers the per-container cap gets
  small (16 MiB at N = 48, about 80 KB or 209 members at N = 10,000) and members beyond it fail
  to fetch (`limitExceeded`) — no corpus file is affected (156,068 output lines identical). A
  document's first call may decode up to twice the budget. Where such a container is still
  read (the writer and Save use the cached fetch, not the share cap), a container over both its
  document and its window share decodes twice on first touch and once more per fetch of each
  further member (13.66; the held-bytes bounds forbid keeping it). The writer's `firstNew` must
  decode every container in full — it collects the references inside every member's body
  (rule W3) — so a writer call on `objstm-overshare.pdf`'s 1 GiB of decoded containers takes
  about 2 s even after the faster inflate of task 13.c6 (half of it skipping the containers'
  white-space tails); the fuzz entry points refuse that file's over-cap page before it.
* **Inspector timings of the long-structure files** were re-measured at the end of Phase 13
  (2026-12-05, quiet machine): all 46 files of `Tests/adversarial` through the inspector's
  `text` and `raster` views finish or end in `limitExceeded` within 2.2 s for the whole file
  (slowest: `page-tree-kids.pdf` `raster`, every page, 2.14 s); the suite's per-call budgets
  (at least 2 s each) are measured in the library.
* **Hostile inputs are generated, not collected.** The adversarial files and the fuzzers'
  inputs come from our own generators, seeds and mutators; no in-the-wild exploit sample
  (§5 item 11) has been run.
* **Sanitizers and the Lean heap**: an out-of-bounds access or a reference-count error on a
  Lean object is invisible to ASan (see [sanitizers.md](sanitizers.md) §2); the proofs and the
  assertions build are what cover it.

## 5. Raising the degree of safety

Ordered roughly by value per effort. The first group is adopted from the independent
security review; those items protect the user even if every current theorem is correct.

### Fix the boundary gaps first (adopted from the independent review)
0a. **Capped reads and true strict mode**: `Api.openFile` stats the file and then reads it
    whole (`readBinFile`), so a growing file allocates before rejection — share the
    inspector's capped read with the API, XFDF import and the overwrite comparison; and make
    `allowRepair := false` *skip* repair work instead of rejecting a repaired result after
    parsing (`repairRefused` rejects post-parse today).
    *Status: done (task 12.1).* One capped read (`SafePdf/Shell/Read.lean`, a budget of cap + 1
    bytes through a handle) serves `Api.openFile`, the viewers' open, XFDF import, font reads
    and Save's disk-state compare and read-back; with `allowRepair := false` no `Repair.*`
    function runs (`openFileLogged_strictOnly`: 0 repair attempts; suite `capped-read`).
0b. **A stoppable, restricted document worker**: run the core plus document-derived font and
    image processing in a child process the GUI can kill; broker file, clipboard and save
    access in the GUI; keep the GUI's credentials out of the child. *Status: done
    (Phases 12 and 13).* The worker confines itself before its first request (macOS; Linux
    since 12.c1 on CI; §2.4) with an empty environment;
    rendering, text and links moved onto it in 12.2c/12.2d, opening, saving and previews in
    13.14a, 13.14b, 13.15 and 13.49; the reach guard (13.16) shows the release GUI roots no
    longer reach the parser, interpreter, rasterizer or writer, except as listed in §4. Left:
    the GUI process itself (item 7).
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
    *Status (Phase 13):* the render work allowance (13.4b) bounds a page render's counted work
    in the library as well, not only under the worker's deadline; the document's object-stream
    cache is capped (13.43, 64 MiB) and one call's containers decode within one budget (13.53,
    13.57); the repair scan's object-stream decodes are budgeted (13.63).
    Still open: the open document's bytes and parse are bounded by `maxInputBytes`, not a pool;
    the allocator's retention of freed memory is measured, not modelled.
0d. **Fresh IVs for encrypted updates**: supply OS randomness at the shell boundary and pass
    it into the pure writer; set an explicit policy for legacy RC4 writes.
    *Status: done (task 12.4).* The GUI passes 64 fresh bytes (`/dev/urandom` and
    `IO.getRandomBytes`) per save as the IV seed and refuses to save an encrypted file without
    them; the worker never chooses the seed (13.13b); every `Spec.Write` theorem holds for every
    seed; RC4 files are written with RC4 and a note, `/DocMDP` P1/P2 documents are refused
    ([crypto-review.md](crypto-review.md)).

### Close the stated proof gaps
1. **C4 conservativity as a theorem** — proven today is *precedence* (a successful strict
   open wins, `openBytes_strict`), not equivalence: the golden fixture
   `Tests/golden/xref/repair-diff.pdf` shows an independent repair scan yielding a different
   object map on a strict-openable file. A real C4 needs explicit hypotheses about which
   files and which observations must agree.
   *Status: proven under explicit, decidable hypotheses (tasks 12.7–12.7h):* `c4`, `c4_free_eq`,
   `c4_bytes` (hypotheses on the bytes), `c4_enc` (encrypted files), `c4_comp_eq` (compressed
   entries) and `c4_enc_comp`; `repair-diff.pdf` fails the hypotheses, as it must.
2. **Error bounds for the rasterizer's numeric surfaces** vs the ℚ model (Plan §4 "if
   feasible") — targeted, not blanket: fill and stroke already run on integer fixed-point
   with grid-rounding lemmas, so the work is bounding the places floats actually enter
   (transforms, flattening tolerances).
   *Status: partly done (tasks 12.8, 12.8b):* transforms, flattening, Type 3 weights, shading
   steps and bilinear sampling are bounded (`Spec/RasterError*.lean`); the open items are listed
   in [raster.md](raster.md).
3. **Crypto functional correctness** — prove RC4/AES/SHA-2 against executable specs
   (HACL*-style); they are small, pure Lean already. Alternatively adopt a verified
   implementation as differential oracle in CI. *Status: open* (outside Phase 13, Decisions
   2026-11-25).
4. **Reading-order heuristic**: keep tested (there is no spec for "reading order"), but pin
   it with property tests (monotonicity lemmas partly exist via C3). *Status: open.*

### Shrink the trusted computing base
5. **External proof checking in CI**: re-check the whole development with an independent
   checker (lean4lean) so the trusted base is the small kernel algorithm, not the Lean
   implementation. *Status: in CI* (job `lean4lean`, every `SafePdf.*` module; green on
   `93a3667`); details below.
6. **Probe the unverified compiler**: run the test suites both interpreted and compiled and
   diff results (cheap, catches Lean→C codegen bugs in our hot paths); track verified-
   codegen work in the Lean ecosystem. *Status: in CI* (job `compiled-vs-interpreted`, below),
   and since Phase 13 the assertions build runs the suites, fuzzing, the adversarial files and
   the pinned corpus with the runtime's array assertions on (task 13.10; §2.2, S1); a failed
   assertion aborts without reading input (13.62, 13.65).
7. **Process-isolate the shell**: run the viewer under an OS sandbox profile — no network,
   read access to the opened file, write access only to the chosen save target (macOS App
   Sandbox / Landlock + seccomp on Linux). This is Dangerzone-style defense in depth *on
   top of* the proofs: it contains Tk/C-shim compromise, which the proofs do not cover.
   *Status: open* (outside Phase 13, Decisions 2026-11-25). Phase 13 took the document work
   out of the GUI process (item 0b), so what such a sandbox would contain is the toolkit, the
   C shim and file and clipboard access, not the parser.
8. **Audit the C shim**: it is small by design; keep it reviewable, consider generating the
   event-dispatch tables from Lean. *Status: partly done:* our C runs under ASan and UBSan in
   CI and is built with stack protection, `_FORTIFY_SOURCE=2` and format warnings (task 13.11);
   no human audit, no generated dispatch tables.

### Strengthen the evidence
9. **Independent adversarial review**: an external red team or audit of core + writer + 
   shell (SafeDocs had DARPA's red team; we have only self-run suites), and a public bug
   bounty once released. *Status: open;* deferred by the human (task 12.9); the material for
   reviewers is prepared ([crypto-review.md](crypto-review.md), this document,
   [oss-fuzz.md](oss-fuzz.md)).
10. **Fuzzing at scale**: OSS-Fuzz onboarding; structure-aware fuzzers for fonts, filters
    and now the *writer* (fuzz marks and documents, assert C7's runtime counterpart);
    add veraPDF and Arlington PDF Model cross-checks of both parsed and written files to
    catch spec misreadings our differential trio shares.
    *Status: in-tree part done (tasks 13.6, 13.7):* eight targets — parser, content
    interpreter, filters and image decoders, font parsers and CMaps, repair, XFDF import, the
    worker protocol decoder, and the writer with C7's run-time counterpart (output = bytes ++
    update, strict reopen, every mark reads back) — in a smoke and a long profile (inputs up to
    4 MiB, linear time budgets) in CI; their findings F1–F4 and F6 are fixed, F5 for new
    marks (`Tests/Fuzz/findings/README.md`). *Open:* OSS-Fuzz (plan only, nothing run under
    libFuzzer, [oss-fuzz.md](oss-fuzz.md)) and the veraPDF and Arlington cross-checks.
11. **Hostile corpus**: extend the adversarial suite with in-the-wild exploit samples
    (FORCEDENTRY-class JBIG2, shadow-attack suites, polyglots) — all should die on the
    excluded-feature or limit paths; document each. *Status: open.* The adversarial suite grew
    by generated long-structure files with time budgets (13.5, 13.38); no collected exploit
    sample has been added.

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
  `project.yaml` draft, blockers); nothing is fuzzed under libFuzzer yet. The in-tree targets
  of Phase 13 are in its targets table.

### Guard the growth edges
12. **The write path is the newest surface**: keep every new annotation kind behind C7
    restatements (done so far: W9–W15 rules each re-prove it); never add an in-place write;
    keep strict-reparse-before-write mandatory.
13. **Supply chain**: toolchain pinned (done); keep the no-dependencies policy for the core
    (no Batteries — keep it out of `Core/` proofs);
    reproducible builds and signed releases before distribution. *Status:* the one Lake
    dependency is the pinned pure-Lean `jpeg2000` decoder (Decisions 2026-11-26), and the core
    uses `Std` ordered sets and maps shipped with the toolchain (Decisions 2026-11-28, 13.2);
    reproducible builds and signed releases are **open** (the macOS app is ad-hoc signed, not
    notarised).
14. **Process discipline** (already policy, worth stating): never widen the grammar without
    extending the proofs; every spec deviation recorded; limits changes need a theorem
    re-check; proof patterns documented against the bus factor.

## Sources

[Plan.md](../Plan.md) §1–§5 (threat model, properties, architecture) ·
[progress.md](../progress.md) exit criteria (theorem names, measurements) ·
[comparison.md](comparison.md) and [safedocs-comparison.md](safedocs-comparison.md)
(project-by-project tables and references: Bogk & Schöpl 2014, Li et al. 2021, Caradoc,
SafeDocs/DaeDaLus PLDI 2024, EverParse/EverCBOR, pdf.js, MuPDF/pdfium, Dangerzone).
