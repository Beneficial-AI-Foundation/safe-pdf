import SafePdf.Core.Error
import SafePdf.Core.Font.Std14

/-!
# The effect layer: capabilities, operations, programs, the reference monitor (task 17.3)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §1–§5.

The shell's effects become Lean values. A program is an `App α`, a deep embedding with
`pure`, `bind`, `op`, `throw` and `tryCatch` constructors over the signature `Op`: one
constructor per primitive the shell may perform. `Op.cap` maps each primitive to its
`Capability`; the enum *includes* `camera`, `microphone` and `network`, and `no_camera`,
`no_microphone`, `no_network` prove that no operation maps to them.

The **reference monitor** `Policy.check` is a pure function of a `Monitor` state and an
operation. The interpreter (`SafePdf.Shell.Run`) applies it before every primitive and does
not perform a refused one; the model semantics `App.Reach` (a relation over configurations of
threads, with an oracle for every result, Tk callbacks and forked tasks as more threads)
applies exactly the same check. The policy theorems therefore hold **for every `App`
program**, whatever its event order or nesting:

* `fs_ops_user_justified`: every file read names a grant minted earlier in the trace by an
  open or save dialog, an overwrite confirmation or the command line; every write names a
  writable grant (save dialog, confirmation, inspector command-line output, or a file directly
  inside an output directory); every metadata query names a granted path, its folder, or a
  resolved name of an allowed query; the startup font read happens only before the first
  event handler is installed (or confinement, or `endStartup`). `fs_ops_covered`: every
  operation with a file-system capability is one of these, so there is no delete. A folder
  listing (`Op.listDir`) and a read of a file directly inside a folder (`Op.readChild`, task
  14.22a: the trust-anchor folder) count as reads of the folder's grant: `listDir_justified`
  and `readChild_justified` add that the name read is a plain file name, so the file lies
  directly inside the granted folder, and that the log records it.
* `tclStream_safe`: no `tcl`/`tclScript` operation in any trace contains `socket`, `open`,
  `exec`, `file` or `send` as a Tcl word (`Tcl.forbidden`, conservative tokenizer
  `Tcl.scriptTokens`).
* `filesTouched_eq_fsOps`: the monitor's file log is the trace's file projection; the passive
  `Op.filesTouched` reads it for the viewer's panel without changing it
  (`filesTouched_log_unchanged`, task 17.8).

This module follows the Core rules: pure, no `partial`, no `!`, no `sorry`.
-/

namespace SafePdf.Shell.Effect

open SafePdf SafePdf.Core.Font

/-! ## Capabilities and grants -/

/-- What an operation can do to the world (Decisions 17.1 §2). The last three exist so that
their absence is a statement: no `Op` maps to them. -/
inductive Capability where
  /-- Read a file's contents. -/
  | fsRead
  /-- Write a file (or create a directory). -/
  | fsWrite
  /-- Ask about a path (exists, is a folder, resolved name, writable). -/
  | fsMeta
  /-- Tcl/Tk: scripts, photo images, dialogs, the event loop. -/
  | ui
  /-- Our own document worker: spawn, send, receive, kill. -/
  | worker
  /-- The process's standard streams. -/
  | stdio
  /-- Monotonic time, sleeping and (task 14.10a) the wall-clock time. -/
  | clock
  /-- Randomness from the operating system. -/
  | random
  /-- Environment variables (a fixed set) and the command line. -/
  | env
  /-- Exit, tasks, references, startup phase and self-confinement. -/
  | lifecycle
  /-- A camera. No operation has it (`no_camera`). -/
  | camera
  /-- A microphone. No operation has it (`no_microphone`). -/
  | microphone
  /-- The network. No operation has it (`no_network`). -/
  | network
  deriving DecidableEq, Repr

/-- Where a grant comes from. -/
inductive Source where
  /-- An open dialog's answer (readable). -/
  | openDialog
  /-- A save dialog's answer (writable). -/
  | saveDialog
  /-- An overwrite confirmation of an opened file (`Op.askChoice`; writable). -/
  | confirmed
  /-- A path named on the command line (readable). -/
  | cli
  /-- An output path named on the command line of the inspector (writable). -/
  | cliOutput
  deriving DecidableEq, Repr

/-- A **grant**: permission to touch `path`. Any value can be built, but the monitor only
honours grants it minted itself (`Monitor.grants`). -/
structure Grant where
  /-- The path. -/
  path : String
  /-- Where it came from. -/
  source : Source
  deriving DecidableEq, Repr

/-- Whether a grant allows writing. -/
def Grant.writable (g : Grant) : Bool :=
  match g.source with
  | .saveDialog | .confirmed | .cliOutput => true
  | .openDialog | .cli => false

/-- The folder of `path` (`.` when it has none); `Viewer.dirOf`. -/
def parentOf (path : String) : String :=
  match (path : System.FilePath).parent with
  | some d => if d.toString.isEmpty then "." else d.toString
  | none => "."

#guard parentOf "paper.pdf" == "." && parentOf "/tmp/x/paper.pdf" == "/tmp/x"

/-- Whether `p` names a file directly inside the folder `dir`: `dir/NAME` with `NAME`
non-empty, without `/`, and neither `.` nor `..`. -/
def isChildPath (dir p : String) : Bool :=
  let pre := (dir ++ "/").toList
  let cs := p.toList
  if pre.isPrefixOf cs then
    let rest := cs.drop pre.length
    !rest.isEmpty && !rest.contains '/' && rest != ['.'] && rest != ['.', '.']
  else false

#guard isChildPath "out" "out/page-1.svg" && !isChildPath "out" "out/a/b" &&
  !isChildPath "out" "out/.." && !isChildPath "out" "out/" && !isChildPath "out" "outx/a"

/-- The path of the entry `name` of the folder `dir`: `dir/name` (task 14.22a; `Op.readChild`
reads it only when `isChildPath dir (childPath dir name)`, i.e. `name` is a plain file name). -/
def childPath (dir name : String) : String := dir ++ "/" ++ name

#guard isChildPath "d" (childPath "d" "a.pem") && !isChildPath "d" (childPath "d" "../x") &&
  !isChildPath "d" (childPath "d" "a/b") && !isChildPath "d" (childPath "d" "") &&
  !isChildPath "d" (childPath "d" "..")

/-- `name` with the extension `ext` added unless it already ends in `.ext` (ignoring case);
`Save.withExt`. -/
def withExt (name ext : String) : String :=
  if name.toLower.endsWith ("." ++ ext.toLower) then name else s!"{name}.{ext}"

#guard withExt "/d/a" "pdf" == "/d/a.pdf" && withExt "/d/a.PDF" "pdf" == "/d/a.PDF"

/-- A metadata query. -/
inductive MetaQuery where
  /-- Whether the path exists. -/
  | pathExists
  /-- Whether it is a folder. -/
  | isDir
  /-- Its resolved absolute name (`IO.FS.realPath`; throws when it does not exist). -/
  | realPath
  /-- Whether it is writable (by this process). -/
  | writable
  /-- Its size in bytes (`System.FilePath.metadata`; throws when it does not exist). -/
  | size
  deriving DecidableEq, Repr

/-- The answer type of a metadata query. -/
def MetaQuery.Result : MetaQuery → Type
  | .realPath => String
  | .pathExists | .isDir | .writable => Bool
  | .size => Nat

/-- The environment variables a program may read (a fixed set; Decisions 17.1 §3). The
test-only knobs of `viewer-test` (`SAFEPDF_VIEWER_PLATFORM`, `SAFEPDF_WORKER_DEADLINE_MS`,
task 17.4a) are not in it: the shipped executables must not even contain their names. -/
inductive EnvKey where
  /-- `HOME`. -/
  | home
  /-- `SAFEPDF_FONT_DIR`. -/
  | fontDir
  /-- `SAFEPDF_SUBST_FONTS`. -/
  | substFonts
  /-- `SAFEPDF_PAGE`. -/
  | page
  /-- `SAFEPDF_RASTER_DIR` (an inspector output folder). -/
  | rasterDir
  /-- `SAFEPDF_RASTER_FORMAT`. -/
  | rasterFormat
  /-- `SAFEPDF_STREAM`. -/
  | stream
  /-- `SAFEPDF_STREAM_OUT` (an inspector output file). -/
  | streamOut
  /-- `SAFEPDF_SVG_DIR` (an inspector output folder). -/
  | svgDir
  /-- `SAFEPDF_SVG_TEXT`. -/
  | svgText
  /-- `SAFEPDF_TEXT_GLYPHS`. -/
  | textGlyphs
  /-- `SAFEPDF_DPI` (the inspector's `raster` view). -/
  | dpi
  /-- `SAFEPDF_VIEWER_GEOMETRY`. -/
  | viewerGeometry
  /-- `SAFEPDF_VIEWER_VIEW`. -/
  | viewerView
  /-- `SAFEPDF_VIEWER_WORKER`. -/
  | viewerWorker
  /-- `SAFEPDF_NOW` (the inspector's `signatures` view: the time, in seconds since the Unix
  epoch; a number, never a path). -/
  | now
  deriving DecidableEq, Repr

/-- The variable's name. -/
def EnvKey.name : EnvKey → String
  | .home => "HOME"
  | .fontDir => "SAFEPDF_FONT_DIR"
  | .substFonts => "SAFEPDF_SUBST_FONTS"
  | .page => "SAFEPDF_PAGE"
  | .rasterDir => "SAFEPDF_RASTER_DIR"
  | .rasterFormat => "SAFEPDF_RASTER_FORMAT"
  | .stream => "SAFEPDF_STREAM"
  | .streamOut => "SAFEPDF_STREAM_OUT"
  | .svgDir => "SAFEPDF_SVG_DIR"
  | .svgText => "SAFEPDF_SVG_TEXT"
  | .textGlyphs => "SAFEPDF_TEXT_GLYPHS"
  | .dpi => "SAFEPDF_DPI"
  | .viewerGeometry => "SAFEPDF_VIEWER_GEOMETRY"
  | .viewerView => "SAFEPDF_VIEWER_VIEW"
  | .viewerWorker => "SAFEPDF_VIEWER_WORKER"
  | .now => "SAFEPDF_NOW"

/-- Whether the variable names an inspector output path (its value may become a writable
command-line grant, `Op.cliGrant`). -/
def EnvKey.isOutput : EnvKey → Bool
  | .rasterDir | .streamOut | .svgDir => true
  | _ => false

/-- A file dialog (`tk_getOpenFile` / `tk_getSaveFile`, rendered by the interpreter's
backend). -/
structure DialogSpec where
  /-- The window title. -/
  title : String
  /-- `-initialdir`. -/
  initialDir : Option String := none
  /-- `-initialfile` (save dialogs). -/
  initialFile : Option String := none
  /-- Further Tk options (`-filetypes …`, `Save.saveDialogOptions`), passed as quoted words. -/
  options : List String := []
  /-- Save dialogs: the extension the program adds when the answer lacks it
  (`withExt`); the monitor grants that name too. -/
  ext : Option String := none
  /-- Which of the program's dialogs this is (e.g. `saveAs`, `attachment`, `xfdfExport`); a
  backend may route it to its own Tcl procedure. -/
  kind : String := ""
  deriving Repr

/-- A choice dialog (`::safepdf::choose`): buttons `(key, label)`, the default and cancel
keys; answering `grantKey` with a target confirms writing into that target. -/
structure ChoiceSpec where
  /-- The window title. -/
  title : String
  /-- The question. -/
  msg : String
  /-- The default key. -/
  dflt : String
  /-- The key of Escape and the close button. -/
  cancel : String := "cancel"
  /-- The buttons, in display order. -/
  buttons : List (String × String)
  /-- The key that authorizes writing into the target. -/
  grantKey : String
  /-- Which of the program's questions this is (e.g. `yesno`: a two-button message box); a
  backend may render it its own way. -/
  kind : String := ""
  deriving Repr

/-- The substitute-font search (`Fonts.SearchConfig`, `Worker.workerFaces`). -/
structure FontReq where
  /-- The home folder (`~/Library/Fonts`). -/
  home : Option String := none
  /-- Further font folders (`$SAFEPDF_FONT_DIR`, the worker's `--font-dir=`). -/
  userDirs : List String := []
  /-- No substitute fonts at all. -/
  noSubst : Bool := false
  deriving Repr

/-- A substitute face found at startup (`Fonts.Found`). -/
structure FontFace where
  /-- The standard-14 face. -/
  face : Std14
  /-- The file. -/
  path : String
  /-- Its contents. -/
  bytes : ByteArray
  /-- The face index in the file. -/
  index : Nat

/-- A worker process started by `Op.workerSpawn` (an index into the interpreter's table). -/
structure WorkerId where
  /-- The index. -/
  id : Nat
  deriving DecidableEq, Repr

/-- What a file entry of the log records. -/
inductive FileKind where
  /-- A content read. -/
  | read
  /-- A write. -/
  | write
  /-- A folder created. -/
  | mkdir
  /-- A metadata query. -/
  | query
  /-- A substitute font read at startup. -/
  | font
  deriving DecidableEq, Repr

/-- One entry of the files-touched log. -/
structure FileEntry where
  /-- What was done. -/
  kind : FileKind
  /-- The path. -/
  path : String
  deriving DecidableEq, Repr

/-! ## Operations and programs -/

mutual
/-- **The operations**, one constructor per primitive (Decisions 17.1 §3). There is no
operation for a camera, a microphone, the network, starting a process other than our worker,
or deleting a file. -/
inductive Op : Type → Type 1 where
  /-- Capped read of the grant's file (`Read.readFile`). -/
  | readFile (g : Grant) (cap : Nat) (kind : LimitKind) : Op (Except Error ByteArray)
  /-- The names of the regular files (symbolic links followed) directly inside the grant's
  folder, in the file system's order (task 14.22a: a trust-anchor folder). Throws when the
  folder cannot be listed. -/
  | listDir (g : Grant) : Op (List String)
  /-- Capped read (`Read.readFile`) of the file `name` directly inside the grant's folder
  (`childPath g.path name`; task 14.22a). The monitor allows it only for a plain file name
  (`isChildPath`): no `/`, not `.` or `..`. -/
  | readChild (g : Grant) (name : String) (cap : Nat) (kind : LimitKind) :
      Op (Except Error ByteArray)
  /-- Write the grant's file in place (`IO.FS.writeBinFile`; the inspector's outputs). -/
  | writeFile (g : Grant) (bytes : ByteArray) : Op Unit
  /-- Atomic write (`Save.writeAtomic`): temporary sibling, read back, rename; the temporary
  file is removed on failure inside this one primitive. `keepMode`: the replaced file's
  permissions are copied first; `resolve`: symbolic links in the grant's path are resolved
  first (`IO.FS.realPath`, falling back to the path). -/
  | writeFileAtomic (g : Grant) (bytes : ByteArray) (keepMode resolve : Bool) : Op Unit
  /-- Create the grant's folder and its parents (`IO.FS.createDirAll`). -/
  | createDirAll (g : Grant) : Op Unit
  /-- A metadata query about a path. -/
  | query (q : MetaQuery) (path : String) : Op q.Result
  /-- Find and read the substitute fonts (`Fonts.findFacesIn`); only during startup. -/
  | startupFonts (req : FontReq) : Op (List FontFace)
  /-- The grant of a path named on the command line (or by an inspector output variable);
  `output`: writable (allowed only when the monitor is configured with `cliOutputs`). -/
  | cliGrant (path : String) (output : Bool) : Op Grant
  /-- The open dialog: the grant of the chosen file, `none` when cancelled. -/
  | askOpen (spec : DialogSpec) : Op (Option Grant)
  /-- The save dialog: the grant of the chosen file, `none` when cancelled. -/
  | askSave (spec : DialogSpec) : Op (Option Grant)
  /-- A choice dialog; answering `spec.grantKey` with a `target` mints a writable
  (`confirmed`) grant of the target's path. Returns the chosen key. -/
  | askChoice (spec : ChoiceSpec) (target : Option Grant) : Op String
  /-- Load Tcl/Tk and register `::safepdf::emit`. -/
  | uiInit : Op Unit
  /-- Evaluate one Tcl command of literal (quoted) words; throws on a Tcl error. -/
  | tcl (words : List String) : Op String
  /-- Evaluate a Tcl script (the program's constant scripts); throws on a Tcl error. -/
  | tclScript (script : String) : Op String
  /-- Replace the pixels of a Tk photo image (RGBA). -/
  | photoPut (name : String) (w h : UInt32) (rgba : ByteArray) : Op Unit
  /-- Install the handler of `::safepdf::emit` (user events); ends the startup phase. -/
  | uiSetHandler (h : Array String → App Unit) : Op Unit
  /-- Run the Tk event loop until the main window is gone or `uiQuit`. -/
  | uiMainLoop : Op Unit
  /-- Make the event loop return. -/
  | uiQuit : Op Unit
  /-- Start our document worker (the executable is fixed by the interpreter) with these
  arguments, an empty environment, piped stdin/stdout. -/
  | workerSpawn (args : Array String) : Op WorkerId
  /-- Write bytes to the worker's stdin and flush. -/
  | workerSend (w : WorkerId) (bytes : ByteArray) : Op Unit
  /-- Read exactly `n` bytes from the worker's stdout (fewer only at end of output);
  `presize`: allocate the buffer at once. -/
  | workerRecv (w : WorkerId) (n : Nat) (presize : Bool) : Op ByteArray
  /-- The worker's exit status if it has exited (reaps it). -/
  | workerPoll (w : WorkerId) : Op (Option UInt32)
  /-- Kill (unless exited) and reap the worker; its exit status. -/
  | workerKill (w : WorkerId) : Op (Option UInt32)
  /-- Stop a worker that missed its deadline after `waitedMs` ms on `what` (a description of the
  request, never document content) and reap it; its exit status (task 13.c7). The shipped
  backends kill it as `workerKill` does; the test executable's backend may first send `SIGABRT`
  and log the stop (`Run.Backend.stopOverdue`). -/
  | workerStopOverdue (w : WorkerId) (what : String) (waitedMs : Nat) : Op (Option UInt32)
  /-- Where our worker executable is and whether it exists (nothing else is asked about it). -/
  | workerFound : Op (String × Bool)
  /-- One read of at most `n` bytes from stdin (empty at end of input). -/
  | readStdin (n : Nat) : Op ByteArray
  /-- Write to stdout (and flush). -/
  | writeStdout (bytes : ByteArray) (flush : Bool) : Op Unit
  /-- Write to stderr (and flush). -/
  | writeStderr (bytes : ByteArray) (flush : Bool) : Op Unit
  /-- Monotonic time in nanoseconds. -/
  | monoNanos : Op Nat
  /-- Wall-clock time: whole seconds since the Unix epoch, UTC (task 14.10a: the time the
  viewer asks the document worker to judge certificate validity at; the worker itself has no
  clock of this kind, S4). -/
  | wallSeconds : Op Int
  /-- Sleep `ms` milliseconds. -/
  | sleep (ms : UInt32) : Op Unit
  /-- Operating-system randomness: `n` bytes of `/dev/urandom` followed by `n` bytes of
  `IO.getRandomBytes`, a failing source left out (`Save.freshSeed`). -/
  | randomBytes (n : Nat) : Op ByteArray
  /-- Read an environment variable of the fixed set. -/
  | getEnv (k : EnvKey) : Op (Option String)
  /-- Flush stdout and stderr, then exit the process. -/
  | exit (code : UInt8) : Op Empty
  /-- End the startup phase (no further `startupFonts`). -/
  | endStartup : Op Unit
  /-- The monitor's files-touched log so far (`Monitor.log`), for the viewer's panel (task
  17.8). Passive: it reads the interpreter's own monitor, touches no file and changes no
  state (`filesTouched_log_unchanged`). -/
  | filesTouched : Op (List FileEntry)
  /-- The worker: the number of environment entries. -/
  | selfEnvCount : Op Nat
  /-- The worker: install the resource fences. -/
  | selfFence (memBytes : UInt64) (cpuS : UInt32) : Op String
  /-- The worker: confine the process (ends the startup phase). -/
  | selfConfine : Op String
  /-- The worker: re-arm the CPU-time fence. -/
  | selfArmCpu : Op Unit
  /-- A new mutable reference. -/
  | newRef {α : Type} (a : α) : Op (IO.Ref α)
  /-- Read a reference. -/
  | getRef {α : Type} (r : IO.Ref α) : Op α
  /-- Write a reference. -/
  | setRef {α : Type} (r : IO.Ref α) (a : α) : Op Unit
  /-- Atomically modify a reference, returning a value. -/
  | modifyGetRef {α β : Type} (r : IO.Ref α) (f : α → β × α) : Op β
  /-- Run a program as a task (`dedicated`: on its own thread). -/
  | fork {α : Type} (p : App α) (dedicated : Bool) : Op (Task (Except IO.Error α))
  /-- Wait for a task. -/
  | await {α : Type} (t : Task α) : Op α
  /-- Wait for the first of several tasks. -/
  | awaitAny {α : Type} (t : Task α) (ts : List (Task α)) : Op α
  /-- Whether a task has finished. -/
  | poll {α : Type} (t : Task α) : Op Bool
  /-- Request cancellation of a task. -/
  | cancel {α : Type} (t : Task α) : Op Unit
  /-- A new promise (its task: `IO.Promise.result?`). -/
  | newPromise {α : Type} [Nonempty α] : Op (IO.Promise α)
  /-- Resolve a promise. -/
  | resolve {α : Type} (p : IO.Promise α) (a : α) : Op Unit

/-- **A program**: a deep embedding, so a `bind` never re-traverses its left side. -/
inductive App : Type → Type 1 where
  /-- A value. -/
  | pure {α : Type} (a : α) : App α
  /-- Sequencing. -/
  | bind {α β : Type} (m : App β) (f : β → App α) : App α
  /-- One operation. -/
  | op {α : Type} (o : Op α) : App α
  /-- Raise an error. -/
  | throw {α : Type} (e : IO.Error) : App α
  /-- Handle an error raised by `m`. -/
  | tryCatch {α : Type} (m : App α) (h : IO.Error → App α) : App α
end

instance : Monad App where
  pure := App.pure
  bind := App.bind

instance : MonadExceptOf IO.Error App where
  throw := App.throw
  tryCatch := App.tryCatch

instance : MonadFinally App where
  tryFinally' x f := do
    let a ← App.tryCatch x fun e => do
      discard (f none)
      App.throw e
    let b ← f (some a)
    return (a, b)

instance {α : Type} : Inhabited (App α) := ⟨App.throw (IO.userError "unreachable")⟩

/-- Performs one operation. -/
def App.perform {α : Type} (o : Op α) : App α := App.op o

/-- A value computed when the program reaches this point (not when it is built): use it for
pure work inside `fork`, whose argument is otherwise evaluated eagerly. -/
def App.lazy {α : Type} (f : Unit → α) : App α := App.bind (App.pure ()) fun u => App.pure (f u)

/-- Exit the process. -/
def App.exit {α : Type} (code : UInt8) : App α :=
  App.bind (App.op (Op.exit code)) fun e => nomatch e

/-! ## Capabilities of the operations -/

/-- **The capability of each operation.** -/
def Op.cap {α : Type} : Op α → Capability
  | .readFile .. | .listDir _ | .readChild .. | .startupFonts _ => .fsRead
  | .writeFile .. | .writeFileAtomic .. | .createDirAll _ => .fsWrite
  | .query .. => .fsMeta
  | .askOpen _ | .askSave _ | .askChoice .. | .uiInit | .tcl _ | .tclScript _ | .photoPut ..
  | .uiSetHandler _ | .uiMainLoop | .uiQuit => .ui
  | .workerSpawn _ | .workerSend .. | .workerRecv .. | .workerPoll _ | .workerKill _
  | .workerStopOverdue .. | .workerFound => .worker
  | .readStdin _ | .writeStdout .. | .writeStderr .. => .stdio
  | .monoNanos | .wallSeconds | .sleep _ => .clock
  | .randomBytes _ => .random
  | .getEnv _ | .cliGrant .. => .env
  | .exit _ | .endStartup | .filesTouched | .selfEnvCount | .selfFence .. | .selfConfine
  | .selfArmCpu
  | .newRef _ | .getRef _ | .setRef .. | .modifyGetRef .. | .fork .. | .await _ | .awaitAny ..
  | .poll _ | .cancel _ | @Op.newPromise _ _ | .resolve .. => .lifecycle

/-- **No operation uses a camera.** -/
theorem no_camera : ∀ {α : Type} (o : Op α), o.cap ≠ .camera := by
  intro α o; cases o <;> simp [Op.cap]

/-- **No operation uses a microphone.** -/
theorem no_microphone : ∀ {α : Type} (o : Op α), o.cap ≠ .microphone := by
  intro α o; cases o <;> simp [Op.cap]

/-- **No operation uses the network.** -/
theorem no_network : ∀ {α : Type} (o : Op α), o.cap ≠ .network := by
  intro α o; cases o <;> simp [Op.cap]

/-! ## Tcl words (the `tclStream_safe` check) -/

namespace Tcl

/-- The Tcl commands the stream must never name (Decisions 17.1 §5). -/
def forbidden : List String := ["socket", "open", "exec", "file", "send"]

/-- Separators of the conservative tokenizer: white space and the Tcl metacharacters
`[ ] { } " ; $ \`, plus `:` (so `::open` yields `open`) and `( )`. -/
def isSep (c : Char) : Bool :=
  c.isWhitespace || c == '[' || c == ']' || c == '{' || c == '}' || c == '"' || c == ';' ||
    c == '$' || c == '\\' || c == ':' || c == '(' || c == ')'

/-- The non-empty pieces of `s` between separators. -/
def tokens (s : String) : List String :=
  (s.splitToList isSep).filter (· != "")

/-- Backslash sequences resolved conservatively: `\n`, `\t`, `\r`, `\v`, `\f`, `\a`, `\b`
and backslash-newline become a space (they separate words when substituted), any other
`\c` becomes `c`. -/
def unescape : List Char → List Char
  | '\\' :: c :: rest =>
    (if c == 'n' || c == 't' || c == 'r' || c == 'v' || c == 'f' || c == 'a' || c == 'b' ||
        c == '\n' then ' ' else c) :: unescape rest
  | c :: rest => c :: unescape rest
  | [] => []

/-- Whether `cs` has a numeric backslash escape (`\xHH`, `\uHHHH`, `\UHHHHHHHH`, `\ooo`),
which could spell any word: such scripts are refused. -/
def numericEscape : List Char → Bool
  | '\\' :: c :: rest =>
    c == 'x' || c == 'u' || c == 'U' || ('0' ≤ c && c ≤ '7') || numericEscape rest
  | _ :: rest => numericEscape rest
  | [] => false

/-- **The words of a script**, conservatively: the tokens of the text as written and of the
text with backslash sequences resolved (`unescape`). Over-approximates the command names
Tcl could see. -/
def scriptTokens (s : String) : List String :=
  tokens s ++ tokens (String.ofList (unescape s.toList))

/-- Commands and options whose arguments Tcl evaluates as scripts (`after`, `bind`, `eval`,
`-command`, …): a `tcl` command containing one is tokenized deeply. -/
def evalWord (w : String) : Bool :=
  ["eval", "uplevel", "after", "bind", "subst", "interp", "namespace", "source", "catch",
    "if", "while", "for", "foreach", "lmap", "proc", "apply", "try", "time", "timerate",
    "trace", "switch", "dict", "wm", "coroutine", "tailcall", "yieldto", "expr",
    "fileevent", "chan", "load", "package", "unknown", "rename", "upvar", "vwait"].contains w ||
    w.endsWith "command"

/-- The words the check examines in the command of literal words `ws`: every word as it is
(each quoted word is one Tcl word), the tokens of the command name, and, when the command
contains an `evalWord`, the tokens of every word. -/
def wordsTokens (ws : List String) : List String :=
  ws ++ (match ws with | w :: _ => scriptTokens w | [] => []) ++
    (if ws.any evalWord then ws.flatMap scriptTokens else [])

#guard tokens "set x [open f]; ::exec ls" == ["set", "x", "open", "f", "exec", "ls"]
#guard !(scriptTokens "puts -file filename; fileevent x").any (forbidden.contains ·)
#guard (scriptTokens "ex\\\nopen").contains "open"
#guard (scriptTokens "ex\\ec").contains "exec"
#guard numericEscape "\\x65xec".toList && !numericEscape "a\\nb\\\\x".toList
#guard !(wordsTokens [".status", "configure", "-text", "open cancelled"]).any (forbidden.contains ·)
#guard (wordsTokens ["after", "10", "open cancelled"]).contains "open"
#guard (wordsTokens ["::exec", "ls"]).contains "exec"

end Tcl

/-- The Tcl words of a `tcl`/`tclScript` operation (empty for every other one). -/
def Op.tclTokens {α : Type} : Op α → List String
  | .tcl ws => Tcl.wordsTokens ws
  | .tclScript s => Tcl.scriptTokens s
  | _ => []

/-- Whether a `tcl`/`tclScript` operation has a numeric backslash escape where it would be
evaluated. -/
def Op.tclNumericEscape {α : Type} : Op α → Bool
  | .tcl ws => ws.any Tcl.evalWord && ws.any (fun w => Tcl.numericEscape w.toList)
  | .tclScript s => Tcl.numericEscape s.toList
  | _ => false

/-! ## Events and the monitor -/

/-- A step of a trace. -/
inductive Event : Type 1 where
  /-- An operation passed the monitor and its primitive started. -/
  | issue {α : Type} (o : Op α)
  /-- The primitive returned `r`. -/
  | ret {α : Type} (o : Op α) (r : α)
  /-- The primitive raised `e`. -/
  | fail {α : Type} (o : Op α) (e : IO.Error)
  /-- The monitor refused the operation: its primitive did not run. -/
  | refuse {α : Type} (o : Op α) (why : String)
  /-- Tk called the installed handler with these words. -/
  | callback (args : Array String)

/-- The grants a returned operation mints. -/
def Op.retMints : {α : Type} → Op α → α → List Grant
  | _, .askOpen _ => fun r => match r with
    | some g => [⟨g.path, .openDialog⟩]
    | none => []
  | _, .askSave spec => fun r => match r with
    | some g => ⟨g.path, .saveDialog⟩ :: (match spec.ext with
      | some e => [⟨withExt g.path e, .saveDialog⟩]
      | none => [])
    | none => []
  | _, .askChoice spec t => fun key => match t with
    | some t => if key == spec.grantKey then [⟨t.path, .confirmed⟩] else []
    | none => []
  | _, _ => fun _ => []

/-- The grants an issued operation mints (`cliGrant`). -/
def Op.issueMints {α : Type} : Op α → List Grant
  | .cliGrant p out => [⟨p, if out then .cliOutput else .cli⟩]
  | _ => []

/-- The grants an event mints. -/
def Event.mints : Event → List Grant
  | .issue o => o.issueMints
  | .ret o r => o.retMints r
  | _ => []

/-- A resolved name returned by a `realPath` query. -/
def Op.retResolved : {α : Type} → Op α → α → List String
  | _, .query q _ => match q with
    | .realPath => fun r => [r]
    | .pathExists | .isDir | .writable | .size => fun _ => []
  | _, _ => fun _ => []

/-- The paths an event makes queryable: each minted grant's path and folder, each resolved
name and its folder. -/
def Event.metaNames (e : Event) : List String :=
  let resolved := match e with
    | .ret o r => o.retResolved r
    | _ => []
  (e.mints.map (·.path) ++ resolved).flatMap fun p => [p, parentOf p]

/-- The files-touched entries of an issued operation. -/
def Op.issueFiles {α : Type} : Op α → List FileEntry
  | .readFile g .. => [⟨.read, g.path⟩]
  | .listDir g => [⟨.read, g.path⟩]
  | .readChild g name .. => [⟨.read, childPath g.path name⟩]
  | .writeFile g _ | .writeFileAtomic g .. => [⟨.write, g.path⟩]
  | .createDirAll g => [⟨.mkdir, g.path⟩]
  | .query _ p => [⟨.query, p⟩]
  | _ => []

/-- The files-touched entries of a returned operation (the fonts read at startup). -/
def Op.retFiles : {α : Type} → Op α → α → List FileEntry
  | _, .startupFonts _ => fun fs => fs.map fun f => ⟨.font, f.path⟩
  | _, _ => fun _ => []

/-- **The file projection of an event.** -/
def Event.files : Event → List FileEntry
  | .issue o => o.issueFiles
  | .ret o r => o.retFiles r
  | _ => []

/-- Whether an issued operation ends the startup phase. -/
def Op.endsStartup {α : Type} : Op α → Bool
  | .uiSetHandler _ | .selfConfine | .endStartup => true
  | _ => false

/-- Whether an event ends the startup phase. -/
def Event.endsStartup : Event → Bool
  | .issue o => o.endsStartup
  | _ => false

/-- Output paths read from the environment (`EnvKey.isOutput`). -/
def Op.retEnv : {α : Type} → Op α → α → List String
  | _, .getEnv k => fun r => match r with
    | some v => if k.isOutput then [v] else []
    | none => []
  | _, _ => fun _ => []

/-- The output paths an event reads from the environment. -/
def Event.envOutputs : Event → List String
  | .ret o r => o.retEnv r
  | _ => []

/-- A short printable name of an operation and its data (traces in tests and logs). -/
def Op.label {α : Type} : Op α → String
  | .readFile g cap _ => s!"readFile {g.path} {cap}"
  | .listDir g => s!"listDir {g.path}"
  | .readChild g name cap _ => s!"readChild {g.path} {name} {cap}"
  | .writeFile g b => s!"writeFile {g.path} {b.size}"
  | .writeFileAtomic g b _ _ => s!"writeFileAtomic {g.path} {b.size}"
  | .createDirAll g => s!"createDirAll {g.path}"
  | .query q p => s!"query {reprStr q} {p}"
  | .startupFonts _ => "startupFonts"
  | .cliGrant p out => s!"cliGrant {p} {out}"
  | .askOpen s => s!"askOpen {s.title}"
  | .askSave s => s!"askSave {s.title}"
  | .askChoice s _ => s!"askChoice {s.title}"
  | .uiInit => "uiInit"
  | .tcl ws => s!"tcl {ws}"
  | .tclScript sc => s!"tclScript {sc.length}"
  | .photoPut n w h _ => s!"photoPut {n} {w}x{h}"
  | .uiSetHandler _ => "uiSetHandler"
  | .uiMainLoop => "uiMainLoop"
  | .uiQuit => "uiQuit"
  | .workerSpawn _ => "workerSpawn"
  | .workerSend w b => s!"workerSend {w.id} {b.size}"
  | .workerRecv w n _ => s!"workerRecv {w.id} {n}"
  | .workerPoll w => s!"workerPoll {w.id}"
  | .workerKill w => s!"workerKill {w.id}"
  | .workerStopOverdue w _ ms => s!"workerStopOverdue {w.id} {ms}"
  | .workerFound => "workerFound"
  | .readStdin n => s!"readStdin {n}"
  | .writeStdout b _ => s!"writeStdout {b.size}"
  | .writeStderr b _ => s!"writeStderr {b.size}"
  | .monoNanos => "monoNanos"
  | .wallSeconds => "wallSeconds"
  | .sleep ms => s!"sleep {ms}"
  | .randomBytes n => s!"randomBytes {n}"
  | .getEnv k => s!"getEnv {k.name}"
  | .exit c => s!"exit {c}"
  | .endStartup => "endStartup"
  | .filesTouched => "filesTouched"
  | .selfEnvCount => "selfEnvCount"
  | .selfFence .. => "selfFence"
  | .selfConfine => "selfConfine"
  | .selfArmCpu => "selfArmCpu"
  | .newRef _ => "newRef"
  | .getRef _ => "getRef"
  | .setRef .. => "setRef"
  | .modifyGetRef .. => "modifyGetRef"
  | .fork .. => "fork"
  | .await _ => "await"
  | .awaitAny .. => "awaitAny"
  | .poll _ => "poll"
  | .cancel _ => "cancel"
  | @Op.newPromise _ _ => "newPromise"
  | .resolve .. => "resolve"

/-- A printable form of a result (`_` where it is not data worth comparing). -/
def Op.retLabel : {α : Type} → Op α → α → String
  | _, .readFile .. | _, .readChild .. => fun r => match r with
    | .ok b => s!"ok {b.size}"
    | .error e => s!"error {reprStr e}"
  | _, .listDir _ => fun r => s!"{r.length} files"
  | _, .query q _ => match q with
    | .realPath => fun r => r
    | .pathExists | .isDir | .writable => fun (r : Bool) => toString r
    | .size => fun (r : Nat) => toString r
  | _, .cliGrant .. => fun g => g.path
  | _, .askOpen _ | _, .askSave _ => fun r => match r with
    | some g => g.path
    | none => "none"
  | _, .askChoice .. | _, .tcl _ | _, .tclScript _ => fun r => r
  | _, .getEnv _ => fun r => toString r
  | _, .startupFonts _ => fun fs => toString (fs.map (·.path))
  | _, .readStdin _ | _, .randomBytes _ | _, .workerRecv .. => fun b => toString b.size
  | _, .filesTouched => fun l => toString l.length
  | _, _ => fun _ => "_"

/-- A printable form of an event. -/
def Event.label : Event → String
  | .issue o => s!"issue {o.label}"
  | .ret o r => s!"ret {o.label} = {o.retLabel r}"
  | .fail o e => s!"fail {o.label}: {e}"
  | .refuse o why => s!"refuse {o.label}: {why}"
  | .callback args => s!"callback {args}"

/-- `1` for a refusal. -/
def Event.refusals : Event → Nat
  | .refuse .. => 1
  | _ => 0

/-- The monitor's fixed configuration. -/
structure MonitorConfig where
  /-- The command line (paths named there may become grants). -/
  args : List String := []
  /-- Whether command-line paths may be writable (the inspector's outputs). -/
  cliOutputs : Bool := false

/-- **The monitor state.** -/
structure Monitor where
  /-- The configuration. -/
  cfg : MonitorConfig
  /-- The grants minted so far. -/
  grants : List Grant := []
  /-- The paths metadata queries may name. -/
  metaPaths : List String := []
  /-- Output paths read from the environment. -/
  envOutputs : List String := []
  /-- Whether the startup phase lasts. -/
  startup : Bool := true
  /-- The files-touched log, in order. -/
  log : List FileEntry := []
  /-- How many operations were refused. -/
  refusals : Nat := 0

/-- The initial monitor. -/
def Monitor.init (cfg : MonitorConfig) : Monitor := { cfg }

/-- **The monitor after an event.** -/
def Monitor.after (s : Monitor) (e : Event) : Monitor :=
  { s with grants := s.grants ++ e.mints
           metaPaths := s.metaPaths ++ e.metaNames
           envOutputs := s.envOutputs ++ e.envOutputs
           startup := s.startup && !e.endsStartup
           log := s.log ++ e.files
           refusals := s.refusals + e.refusals }

/-- The monitor's verdict. -/
inductive Decision where
  /-- Perform the primitive. -/
  | allow
  /-- Do not perform it. -/
  | refuse (why : String)
  deriving DecidableEq, Repr

/-- `allow` when `b`, else `refuse why`. -/
def Decision.need (b : Bool) (why : String) : Decision :=
  if b then .allow else .refuse why

/-- An allowing `need` had its condition. -/
theorem Decision.need_allow {b : Bool} {why : String} (h : Decision.need b why = .allow) :
    b = true := by
  cases b <;> simp_all [Decision.need]

/-- Whether the monitor honours `g` for reading: it minted it. -/
def Monitor.canRead (s : Monitor) (g : Grant) : Bool := s.grants.contains g

/-- Whether the monitor honours `g` for writing: it minted it and it is writable, or it names a
file directly inside a minted command-line output folder. -/
def Monitor.canWrite (s : Monitor) (g : Grant) : Bool :=
  (s.grants.contains g && g.writable) ||
    s.grants.any fun d => d.source == .cliOutput && isChildPath d.path g.path

/-- Whether `p` is named by the command line (an argument, or the value of an `--opt=` one) or
by an inspector output variable read earlier. -/
def Monitor.cliNamed (s : Monitor) (p : String) : Bool :=
  s.cfg.args.any (fun a => a == p || a.endsWith ("=" ++ p)) || s.envOutputs.contains p

/-- **The reference monitor.** -/
def Policy.check (s : Monitor) : {α : Type} → Op α → Decision
  | _, .readFile g .. => .need (s.canRead g) s!"read of {g.path}: no grant"
  | _, .listDir g => .need (s.canRead g) s!"listing of {g.path}: no grant"
  | _, .readChild g name .. =>
    .need (s.canRead g && isChildPath g.path (childPath g.path name))
      s!"read of {childPath g.path name}: not a file directly inside a granted folder"
  | _, .writeFile g _ | _, .writeFileAtomic g .. | _, .createDirAll g =>
    .need (s.canWrite g) s!"write of {g.path}: no writable grant"
  | _, .query _ p => .need (s.metaPaths.contains p) s!"query of {p}: not a granted path"
  | _, .startupFonts _ => .need s.startup "font read after startup"
  | _, .cliGrant p out =>
    .need (s.cliNamed p && (!out || s.cfg.cliOutputs)) s!"{p} is not a command-line path"
  | _, .askChoice _ (some t) => .need (s.grants.contains t) s!"confirm of {t.path}: no grant"
  | _, .tcl ws =>
    .need (!(Op.tcl ws).tclTokens.any (Tcl.forbidden.contains ·) &&
      !(Op.tcl ws).tclNumericEscape) "a forbidden Tcl word"
  | _, .tclScript sc =>
    .need (!(Op.tclScript sc).tclTokens.any (Tcl.forbidden.contains ·) &&
      !(Op.tclScript sc).tclNumericEscape) "a forbidden Tcl word"
  | _, _ => .allow

/-- The error a refused operation raises (the interpreter and the model alike). -/
def Policy.refusalError (why : String) : IO.Error :=
  .userError s!"capability monitor refused: {why}"

/-- Operations the monitor always allows and that leave its state alone: the interpreter may
skip the monitor for them when it does not record (`passive_transparent`). -/
def Op.passive {α : Type} : Op α → Bool
  | .uiInit | .photoPut .. | .uiMainLoop | .uiQuit | .workerSpawn _ | .workerSend ..
  | .workerRecv .. | .workerPoll _ | .workerKill _ | .workerStopOverdue .. | .workerFound
  | .readStdin _ | .writeStdout ..
  | .writeStderr .. | .monoNanos | .wallSeconds | .sleep _ | .randomBytes _ | .exit _
  | .filesTouched
  | .selfEnvCount
  | .selfFence .. | .selfArmCpu | .newRef _ | .getRef _ | .setRef .. | .modifyGetRef ..
  | .fork .. | .await _ | .awaitAny .. | .poll _ | .cancel _ | @Op.newPromise _ _ | .resolve .. => true
  | _ => false

/-- A passive operation is allowed in every state and changes nothing. -/
theorem passive_transparent {α : Type} (o : Op α) (h : o.passive = true) (s : Monitor) :
    Policy.check s o = .allow ∧ s.after (.issue o) = s ∧ ∀ r, s.after (.ret o r) = s := by
  cases o <;> simp_all [Op.passive, Policy.check, Monitor.after, Event.mints, Event.metaNames,
    Event.envOutputs, Event.endsStartup, Event.files, Event.refusals, Op.issueMints,
    Op.retMints, Op.retResolved, Op.retEnv, Op.issueFiles, Op.retFiles, Op.endsStartup]

/-! ## The model semantics -/

/-- A continuation: what to do with a value of type `α` to finish with a `β`. -/
inductive Stack : Type → Type → Type 1 where
  /-- Finished. -/
  | done {β : Type} : Stack β β
  /-- Continue with `f`. -/
  | bind {α γ β : Type} (f : α → App γ) (k : Stack γ β) : Stack α β
  /-- An error handler around the rest. -/
  | handle {α β : Type} (h : IO.Error → App α) (k : Stack α β) : Stack α β

/-- A thread of the model. -/
inductive Thread : Type 1 where
  /-- Running `p` with continuation `k`. -/
  | run {α β : Type} (p : App α) (k : Stack α β)
  /-- Waiting for the result of `o`, which passed the monitor. -/
  | wait {α β : Type} (o : Op α) (k : Stack α β)

/-- Silent steps of a thread (no operation). -/
inductive Thread.Silent : Thread → Thread → Prop
  /-- Enter a `bind`. -/
  | bind {α γ β : Type} (m : App γ) (f : γ → App α) (k : Stack α β) :
      Thread.Silent (.run (.bind m f) k) (.run m (.bind f k))
  /-- Enter a `tryCatch`. -/
  | tryCatch {α β : Type} (m : App α) (h : IO.Error → App α) (k : Stack α β) :
      Thread.Silent (.run (.tryCatch m h) k) (.run m (.handle h k))
  /-- A value meets a continuation. -/
  | pureBind {α γ β : Type} (a : α) (f : α → App γ) (k : Stack γ β) :
      Thread.Silent (.run (.pure a) (.bind f k)) (.run (f a) k)
  /-- A value leaves a handler. -/
  | pureHandle {α β : Type} (a : α) (h : IO.Error → App α) (k : Stack α β) :
      Thread.Silent (.run (.pure a) (.handle h k)) (.run (.pure a) k)
  /-- An error skips a continuation. -/
  | throwBind {α γ β : Type} (e : IO.Error) (f : α → App γ) (k : Stack γ β) :
      Thread.Silent (.run (App.throw (α := α) e) (.bind f k)) (.run (App.throw (α := γ) e) k)
  /-- An error meets a handler. -/
  | throwHandle {α β : Type} (e : IO.Error) (h : IO.Error → App α) (k : Stack α β) :
      Thread.Silent (.run (App.throw e) (.handle h k)) (.run (h e) k)

/-- A finished thread. -/
inductive Thread.Done : Thread → Prop
  /-- With a value. -/
  | pure {β : Type} (a : β) : Thread.Done (.run (.pure a) (Stack.done (β := β)))
  /-- With an error. -/
  | throw {β : Type} (e : IO.Error) : Thread.Done (.run (App.throw (α := β) e) Stack.done)

/-- The threads an issued operation starts (`fork`). -/
def Op.spawned {α : Type} : Op α → List Thread
  | .fork p _ => [.run p .done]
  | _ => []

/-- The handlers an issued operation installs (`uiSetHandler`). -/
def Op.handlers {α : Type} : Op α → List (Array String → App Unit)
  | .uiSetHandler h => [h]
  | _ => []

/-- A configuration of the model. -/
structure Config where
  /-- The threads (the main program, forked tasks, running Tk callbacks). -/
  threads : List Thread
  /-- The installed event handlers. -/
  handlers : List (Array String → App Unit)
  /-- The monitor. -/
  mon : Monitor
  /-- The trace so far, in order. -/
  trace : List Event

/-- **One step of the model.** Any thread may step (interleaving); an operation is checked by
`Policy.check` exactly as the interpreter checks it; every result comes from an oracle (any
value of the result type, or any error); an installed handler may be called at any time with
any words. -/
inductive Step : Config → Config → Prop
  /-- A silent thread step. -/
  | silent (pre post : List Thread) (t t' : Thread) hs m tr :
      Thread.Silent t t' →
      Step ⟨pre ++ t :: post, hs, m, tr⟩ ⟨pre ++ t' :: post, hs, m, tr⟩
  /-- A finished thread leaves. -/
  | finish (pre post : List Thread) (t : Thread) hs m tr :
      Thread.Done t → Step ⟨pre ++ t :: post, hs, m, tr⟩ ⟨pre ++ post, hs, m, tr⟩
  /-- An allowed operation starts. -/
  | issue {α β : Type} (pre post : List Thread) (o : Op α) (k : Stack α β) hs m tr :
      Policy.check m o = .allow →
      Step ⟨pre ++ .run (.op o) k :: post, hs, m, tr⟩
        ⟨pre ++ .wait o k :: post ++ o.spawned, hs ++ o.handlers, m.after (.issue o),
          tr ++ [.issue o]⟩
  /-- A refused operation raises `Policy.refusalError` instead. -/
  | refuse {α β : Type} (pre post : List Thread) (o : Op α) (k : Stack α β) hs m tr why :
      Policy.check m o = .refuse why →
      Step ⟨pre ++ .run (.op o) k :: post, hs, m, tr⟩
        ⟨pre ++ .run (App.throw (Policy.refusalError why)) k :: post, hs,
          m.after (.refuse o why), tr ++ [.refuse o why]⟩
  /-- An operation returns (the oracle's `r`). -/
  | ret {α β : Type} (pre post : List Thread) (o : Op α) (k : Stack α β) hs m tr (r : α) :
      Step ⟨pre ++ .wait o k :: post, hs, m, tr⟩
        ⟨pre ++ .run (.pure r) k :: post, hs, m.after (.ret o r), tr ++ [.ret o r]⟩
  /-- An operation fails (the oracle's `e`). -/
  | fail {α β : Type} (pre post : List Thread) (o : Op α) (k : Stack α β) hs m tr
      (e : IO.Error) :
      Step ⟨pre ++ .wait o k :: post, hs, m, tr⟩
        ⟨pre ++ .run (App.throw e) k :: post, hs, m.after (.fail o e), tr ++ [.fail o e]⟩
  /-- Tk calls an installed handler. -/
  | callback (ts : List Thread) hs m tr (h : Array String → App Unit) (args : Array String) :
      h ∈ hs →
      Step ⟨ts, hs, m, tr⟩
        ⟨ts ++ [.run (h args) .done], hs, m.after (.callback args), tr ++ [.callback args]⟩

/-- **The reachable configurations of a program** `p` under the monitor configuration `mc`. -/
inductive App.Reach {α : Type} (mc : MonitorConfig) (p : App α) : Config → Prop
  /-- The start: one thread, nothing installed, the initial monitor, an empty trace. -/
  | start : App.Reach mc p ⟨[.run p .done], [], Monitor.init mc, []⟩
  /-- One more step. -/
  | step {c c' : Config} : App.Reach mc p c → Step c c' → App.Reach mc p c'

/-! ## An executable run of the model (for the test suite) -/

/-- An oracle: the result (or error) of each operation. -/
structure Oracle where
  /-- The answer to an operation. -/
  answer : {β : Type} → Op β → Except IO.Error β

/-- **The model run of one thread** for at most `n` steps: the same steps as `Step` with the
oracle's answers, every operation answered at once (forked tasks and callbacks never
scheduled). Returns the monitor, the trace and the thread reached. `simulate_reach` shows the
result is a reachable configuration. -/
def simulate (o : Oracle) : Nat → Monitor → List Event → Thread → Monitor × List Event × Thread
  | 0, m, tr, t => (m, tr, t)
  | n + 1, m, tr, .run (.bind x f) k => simulate o n m tr (.run x (.bind f k))
  | n + 1, m, tr, .run (.tryCatch x h) k => simulate o n m tr (.run x (.handle h k))
  | n + 1, m, tr, .run (.pure a) (.bind f k) => simulate o n m tr (.run (f a) k)
  | n + 1, m, tr, .run (.pure a) (.handle _ k) => simulate o n m tr (.run (.pure a) k)
  | _ + 1, m, tr, t@(.run (.pure _) .done) => (m, tr, t)
  | n + 1, m, tr, .run (.throw e) (.bind _ k) => simulate o n m tr (.run (.throw e) k)
  | n + 1, m, tr, .run (.throw e) (.handle h k) => simulate o n m tr (.run (h e) k)
  | _ + 1, m, tr, t@(.run (.throw _) .done) => (m, tr, t)
  | n + 1, m, tr, .run (.op op) k =>
    match Policy.check m op with
    | .allow => simulate o n (m.after (.issue op)) (tr ++ [.issue op]) (.wait op k)
    | .refuse why =>
      simulate o n (m.after (.refuse op why)) (tr ++ [.refuse op why])
        (.run (.throw (Policy.refusalError why)) k)
  | n + 1, m, tr, .wait op k =>
    match o.answer op with
    | .ok r => simulate o n (m.after (.ret op r)) (tr ++ [.ret op r]) (.run (.pure r) k)
    | .error e => simulate o n (m.after (.fail op e)) (tr ++ [.fail op e]) (.run (.throw e) k)

/-- **The model run is a run of the model**: from a reachable configuration whose first thread
is `t`, `simulate` reaches a reachable configuration. -/
theorem simulate_reach {α : Type} (mc : MonitorConfig) (p : App α) (o : Oracle) (n : Nat)
    (m : Monitor) (tr : List Event) (t : Thread) (rest : List Thread)
    (hs : List (Array String → App Unit)) (h : App.Reach mc p ⟨t :: rest, hs, m, tr⟩) :
    ∃ rest' hs', App.Reach mc p
      ⟨(simulate o n m tr t).2.2 :: rest', hs', (simulate o n m tr t).1,
        (simulate o n m tr t).2.1⟩ := by
  induction n, m, tr, t using simulate.induct (o := o) generalizing rest hs with
  | case1 => exact ⟨rest, hs, by simpa [simulate] using h⟩
  | case2 n m tr _ _ _ x f k ih =>
    simp only [simulate]
    exact ih rest hs (.step h (.silent [] rest _ _ hs m tr (.bind x f k)))
  | case3 n m tr _ _ x hh k ih =>
    simp only [simulate]
    exact ih rest hs (.step h (.silent [] rest _ _ hs m tr (.tryCatch x hh k)))
  | case4 n m tr _ _ a _ f k ih =>
    simp only [simulate]
    exact ih rest hs (.step h (.silent [] rest _ _ hs m tr (.pureBind a f k)))
  | case5 n m tr _ _ a hh k ih =>
    simp only [simulate]
    exact ih rest hs (.step h (.silent [] rest _ _ hs m tr (.pureHandle a hh k)))
  | case6 => exact ⟨rest, hs, by simpa [simulate] using h⟩
  | case7 n m tr _ _ e _ f k ih =>
    simp only [simulate]
    exact ih rest hs (.step h (.silent [] rest _ _ hs m tr (.throwBind e f k)))
  | case8 n m tr _ _ e hh k ih =>
    simp only [simulate]
    exact ih rest hs (.step h (.silent [] rest _ _ hs m tr (.throwHandle e hh k)))
  | case9 => exact ⟨rest, hs, by simpa [simulate] using h⟩
  | case10 n m tr _ _ op k hc ih =>
    simp only [simulate, hc]
    exact ih (rest ++ op.spawned) (hs ++ op.handlers)
      (.step h (.issue [] rest op k hs m tr hc))
  | case11 n m tr _ _ op k why hc ih =>
    simp only [simulate, hc]
    exact ih rest hs (.step h (.refuse [] rest op k hs m tr why hc))
  | case12 n m tr _ _ op k r hc ih =>
    simp only [simulate, hc]
    exact ih rest hs (.step h (.ret [] rest op k hs m tr r))
  | case13 n m tr _ _ op k e hc ih =>
    simp only [simulate, hc]
    exact ih rest hs (.step h (.fail [] rest op k hs m tr e))

/-! ## The invariant: the monitor is the fold of the trace, every event was checked -/

/-- What the monitor required of an event in state `s`. -/
def Event.Checked (s : Monitor) : Event → Prop
  | .issue o => Policy.check s o = .allow
  | _ => True

/-- Every event of a trace was checked against the monitor state before it. -/
def Checked : Monitor → List Event → Prop
  | _, [] => True
  | s, e :: es => e.Checked s ∧ Checked (s.after e) es

/-- `Checked` splits over an append. -/
theorem checked_append (s : Monitor) (l₁ l₂ : List Event) :
    Checked s (l₁ ++ l₂) ↔ Checked s l₁ ∧ Checked (l₁.foldl Monitor.after s) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [Checked]
  | cons e es ih => simp [Checked, ih, and_assoc]

/-- The fields of the monitor after a trace. -/
theorem foldl_after (s : Monitor) (l : List Event) :
    (l.foldl Monitor.after s).cfg = s.cfg ∧
    (l.foldl Monitor.after s).grants = s.grants ++ l.flatMap Event.mints ∧
    (l.foldl Monitor.after s).metaPaths = s.metaPaths ++ l.flatMap Event.metaNames ∧
    (l.foldl Monitor.after s).envOutputs = s.envOutputs ++ l.flatMap Event.envOutputs ∧
    (l.foldl Monitor.after s).startup = (s.startup && l.all (fun e => !e.endsStartup)) ∧
    (l.foldl Monitor.after s).log = s.log ++ l.flatMap Event.files := by
  induction l generalizing s with
  | nil => simp
  | cons e es ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (s.after e)
    simp only [List.foldl_cons]
    refine ⟨by rw [h1]; rfl, by rw [h2]; simp [Monitor.after], by rw [h3]; simp [Monitor.after],
      by rw [h4]; simp [Monitor.after], by rw [h5]; simp [Monitor.after, Bool.and_assoc],
      by rw [h6]; simp [Monitor.after]⟩

/-- **The invariant of reachable configurations.** -/
theorem reach_inv {α : Type} {mc : MonitorConfig} {p : App α} {c : Config}
    (h : App.Reach mc p c) :
    c.mon = c.trace.foldl Monitor.after (Monitor.init mc) ∧ Checked (Monitor.init mc) c.trace := by
  induction h with
  | start => simp [Checked]
  | step _ hs ih =>
    obtain ⟨hm, hc⟩ := ih
    cases hs <;> simp only at hm hc ⊢ <;>
      first
      | exact ⟨hm, hc⟩
      | refine ⟨by rw [hm, List.foldl_append]; rfl, (checked_append _ _ _).2 ⟨hc, ?_⟩⟩
        simp only [Checked, Event.Checked, and_true]
        try (rw [← hm]; assumption)

/-- An issued event in a reachable trace passed the check against the monitor that the
events before it built. -/
theorem reach_issue_checked {α β : Type} {mc : MonitorConfig} {p : App α} {c : Config}
    (h : App.Reach mc p c) {pre post : List Event} {o : Op β}
    (he : c.trace = pre ++ Event.issue o :: post) :
    Policy.check (pre.foldl Monitor.after (Monitor.init mc)) o = .allow := by
  have hc := (reach_inv h).2
  rw [he, checked_append] at hc
  exact hc.2.1

/-! ## The theorems -/

/-- **A user-justified mint**: the event that created a grant. -/
inductive UserMint : Event → Grant → Prop
  /-- The open dialog returned the file. -/
  | opened (spec : DialogSpec) (g : Grant) :
      UserMint (.ret (.askOpen spec) (some g)) ⟨g.path, .openDialog⟩
  /-- The save dialog returned the file. -/
  | saved (spec : DialogSpec) (g : Grant) :
      UserMint (.ret (.askSave spec) (some g)) ⟨g.path, .saveDialog⟩
  /-- The save dialog returned the file without the dialog's extension, which was added. -/
  | savedExt (spec : DialogSpec) (g : Grant) (e : String) :
      spec.ext = some e →
      UserMint (.ret (.askSave spec) (some g)) ⟨withExt g.path e, .saveDialog⟩
  /-- The user confirmed writing into `t` in a choice dialog. -/
  | confirmed (spec : ChoiceSpec) (t : Grant) :
      UserMint (.ret (.askChoice spec (some t)) spec.grantKey) ⟨t.path, .confirmed⟩
  /-- A command-line path (`cliGrant`, allowed only for a path named by the command line or
  an inspector output variable). -/
  | cli (p : String) (out : Bool) :
      UserMint (.issue (.cliGrant p out)) ⟨p, if out then .cliOutput else .cli⟩

/-- Every grant a returned operation mints is a `UserMint`. -/
theorem retMints_user {α : Type} (o : Op α) (r : α) (g : Grant) (h : g ∈ o.retMints r) :
    UserMint (.ret o r) g := by
  cases o <;> simp [Op.retMints] at h
  case askOpen spec =>
    cases r <;> simp at h
    subst h; exact .opened _ _
  case askSave spec =>
    cases r with
    | none => simp at h
    | some g0 =>
      simp only at h
      rcases List.mem_cons.1 h with h | h
      · subst h; exact .saved _ _
      · cases hx : spec.ext with
        | none => simp [hx] at h
        | some e => simp [hx] at h; subst h; exact .savedExt _ _ _ hx
  case askChoice spec t =>
    cases t with
    | none => simp at h
    | some t =>
      simp only at h
      by_cases hk : r = spec.grantKey
      · subst hk; simp at h; subst h; exact .confirmed _ _
      · simp [hk] at h

/-- Every grant an event mints is a `UserMint`. -/
theorem mints_user (e : Event) (g : Grant) (h : g ∈ e.mints) : UserMint e g := by
  cases e with
  | issue o =>
    cases o <;> simp [Event.mints, Op.issueMints] at h
    subst h; exact .cli _ _
  | ret o r => exact retMints_user o r g h
  | _ => simp [Event.mints] at h

/-- The grant an issued read uses: the file's (`readFile`), or the folder's for a listing
(`listDir`) or a read of a file directly inside it (`readChild`, task 14.22a; the file itself
is `childPath g.path name`, `readChild_justified`). -/
def Event.readTarget : Event → Option Grant
  | .issue (.readFile g ..) => some g
  | .issue (.listDir g) => some g
  | .issue (.readChild g ..) => some g
  | _ => none

/-- The grant an issued write uses. -/
def Event.writeTarget : Event → Option Grant
  | .issue (.writeFile g _) | .issue (.writeFileAtomic g ..) | .issue (.createDirAll g) => some g
  | _ => none

/-- The path an issued metadata query names. -/
def Event.metaTarget : Event → Option String
  | .issue (.query _ p) => some p
  | _ => none

/-- Whether the event issues the startup font read. -/
def Event.isFontRead : Event → Bool
  | .issue (.startupFonts _) => true
  | _ => false

/-- The target of an issued overwrite confirmation. -/
def Event.confirmTarget : Event → Option Grant
  | .issue (.askChoice _ (some t)) => some t
  | _ => none

/-- **Every operation with a file-system capability is a read, a write, a metadata query or the
startup font read**, each covered by `fs_ops_user_justified`; there is no other file
operation, in particular no delete. -/
theorem fs_ops_covered {α : Type} (o : Op α)
    (h : o.cap = .fsRead ∨ o.cap = .fsWrite ∨ o.cap = .fsMeta) :
    (Event.issue o).readTarget.isSome ∨ (Event.issue o).writeTarget.isSome ∨
      (Event.issue o).metaTarget.isSome ∨ (Event.issue o).isFontRead := by
  cases o <;> simp_all [Op.cap, Event.readTarget, Event.writeTarget, Event.metaTarget,
    Event.isFontRead]

/-- **File operations happen only at the user's request.** In every reachable trace of every
program, for an event `e` with the events `pre` before it:
* a read's grant was minted in `pre` by an open or save dialog, a confirmation or the
  command line (`UserMint`);
* a write's grant was minted in `pre` and is writable (save dialog, confirmation, inspector
  output), or names a file directly inside an inspector output folder minted in `pre`;
* a metadata query names a path made queryable in `pre` (a minted grant's path or folder, or
  a resolved name of an allowed query, or its folder);
* the startup font read comes before any event that ends startup (handler installed,
  confinement, `endStartup`);
* an overwrite confirmation's target was minted in `pre`. -/
theorem fs_ops_user_justified {α : Type} (mc : MonitorConfig) (p : App α) (c : Config)
    (hr : App.Reach mc p c) (pre post : List Event) (e : Event)
    (he : c.trace = pre ++ e :: post) :
    (∀ g, e.readTarget = some g → ∃ e' ∈ pre, UserMint e' g) ∧
    (∀ g, e.writeTarget = some g →
      (∃ e' ∈ pre, UserMint e' g ∧ g.writable = true) ∨
      (∃ d, ∃ e' ∈ pre, UserMint e' d ∧ d.source = .cliOutput ∧ isChildPath d.path g.path = true)) ∧
    (∀ path, e.metaTarget = some path → ∃ e' ∈ pre, path ∈ e'.metaNames) ∧
    (e.isFontRead = true → ∀ e' ∈ pre, e'.endsStartup = false) ∧
    (∀ t, e.confirmTarget = some t → ∃ e' ∈ pre, UserMint e' t) := by
  obtain ⟨-, hg, hmeta, -, hst, -⟩ := foldl_after (Monitor.init mc) pre
  have init : (Monitor.init mc).grants = [] ∧ (Monitor.init mc).metaPaths = [] ∧
      (Monitor.init mc).startup = true := ⟨rfl, rfl, rfl⟩
  have minted : ∀ g, g ∈ (pre.foldl Monitor.after (Monitor.init mc)).grants →
      ∃ e' ∈ pre, UserMint e' g := by
    intro g hm
    rw [hg, init.1, List.nil_append, List.mem_flatMap] at hm
    obtain ⟨e', he', hm⟩ := hm
    exact ⟨e', he', mints_user e' g hm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg'
    cases e with
    | issue o =>
      cases o <;> simp [Event.readTarget] at hg' <;> subst hg'
      · exact minted _ (List.contains_iff_mem.1 (Decision.need_allow (reach_issue_checked hr he)))
      · exact minted _ (List.contains_iff_mem.1 (Decision.need_allow (reach_issue_checked hr he)))
      · have hc := Decision.need_allow (reach_issue_checked hr he)
        rw [Bool.and_eq_true] at hc
        exact minted _ (List.contains_iff_mem.1 hc.1)
    | _ => simp [Event.readTarget] at hg'
  · intro g hg'
    have go : (pre.foldl Monitor.after (Monitor.init mc)).canWrite g = true →
        (∃ e' ∈ pre, UserMint e' g ∧ g.writable = true) ∨
        (∃ d, ∃ e' ∈ pre, UserMint e' d ∧ d.source = .cliOutput ∧
          isChildPath d.path g.path = true) := by
      intro hc
      simp only [Monitor.canWrite, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
        beq_iff_eq] at hc
      rcases hc with ⟨hc, hw⟩ | ⟨d, hd, hs, hch⟩
      · exact .inl ((minted g (List.contains_iff_mem.1 hc)).elim fun e' ⟨h1, h2⟩ =>
          ⟨e', h1, h2, hw⟩)
      · obtain ⟨e', h1, h2⟩ := minted d hd
        exact .inr ⟨d, e', h1, h2, hs, hch⟩
    cases e with
    | issue o =>
      cases o <;> simp [Event.writeTarget] at hg' <;> subst hg' <;>
        exact go (Decision.need_allow (reach_issue_checked hr he))
    | _ => simp [Event.writeTarget] at hg'
  · intro path hp
    cases e with
    | issue o =>
      cases o <;> simp [Event.metaTarget] at hp
      subst hp
      have hc := List.contains_iff_mem.1 (Decision.need_allow (reach_issue_checked hr he))
      rw [hmeta, init.2.1, List.nil_append, List.mem_flatMap] at hc
      exact hc
    | _ => simp [Event.metaTarget] at hp
  · intro hf
    cases e with
    | issue o =>
      cases o <;> simp [Event.isFontRead] at hf
      have hc := Decision.need_allow (reach_issue_checked hr he)
      rw [hst, init.2.2, Bool.true_and, List.all_eq_true] at hc
      intro e' he'
      simpa using hc e' he'
    | _ => simp [Event.isFontRead] at hf
  · intro t ht
    cases e with
    | issue o =>
      cases o <;> simp [Event.confirmTarget] at ht
      rename_i spec t'
      cases t' <;> simp at ht
      subst ht
      exact minted _ (List.contains_iff_mem.1 (Decision.need_allow (reach_issue_checked hr he)))
    | _ => simp [Event.confirmTarget] at ht

/-- The Tcl words of an issued event. -/
def Event.tclTokens : Event → List String
  | .issue o => o.tclTokens
  | _ => []

/-- Whether an issued event's Tcl has a numeric escape where it would be evaluated. -/
def Event.tclNumericEscape : Event → Bool
  | .issue o => o.tclNumericEscape
  | _ => false

/-- An environment value enters `envOutputs` only as the answer to a `getEnv` of an output
variable. -/
theorem mem_envOutputs {path : String} {e : Event} (h : path ∈ e.envOutputs) :
    ∃ k, k.isOutput = true ∧ e = .ret (.getEnv k) (some path) := by
  cases e with
  | ret o r =>
    cases o <;> simp [Event.envOutputs, Op.retEnv] at h
    case getEnv k =>
      cases r with
      | none => simp at h
      | some v =>
        by_cases hk : k.isOutput = true
        · simp [hk] at h; subst h; exact ⟨k, hk, rfl⟩
        · simp [hk] at h
  | _ => simp [Event.envOutputs] at h

/-- **Command-line grants name only command-line paths** (the rule `Monitor.cliNamed` that
`fs_ops_user_justified`'s `UserMint.cli` leaves to the monitor). In every reachable trace of
every program, an issued `cliGrant path out` names a command-line argument (`path` itself or
an argument ending in `=path`), or a value that an earlier `getEnv` of an output variable
returned; and a writable one (`out`) needs a monitor configured for outputs (the
inspector). -/
theorem cliGrant_named {α : Type} (mc : MonitorConfig) (p : App α) (c : Config)
    (hr : App.Reach mc p c) (pre post : List Event) (path : String) (out : Bool)
    (he : c.trace = pre ++ Event.issue (Op.cliGrant path out) :: post) :
    ((∃ a ∈ mc.args, a = path ∨ a.endsWith ("=" ++ path) = true) ∨
      ∃ e' ∈ pre, ∃ k, k.isOutput = true ∧ e' = .ret (.getEnv k) (some path)) ∧
    (out = true → mc.cliOutputs = true) := by
  have hc := Decision.need_allow (reach_issue_checked hr he)
  obtain ⟨hcfg, -, -, henv, -, -⟩ := foldl_after (Monitor.init mc) pre
  simp only [Monitor.cliNamed, hcfg, henv, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨hn, ho⟩ := hc
  refine ⟨?_, fun hout => ?_⟩
  · rcases hn with ⟨a, ha, h⟩ | h
    · exact .inl ⟨a, ha, h⟩
    · right
      have h' : path ∈ (Monitor.init mc).envOutputs ++ pre.flatMap Event.envOutputs :=
        List.contains_iff_mem.1 h
      simp only [Monitor.init, List.nil_append, List.mem_flatMap] at h'
      obtain ⟨e', he', hm⟩ := h'
      exact ⟨e', he', mem_envOutputs hm⟩
  · simp [hout] at ho; simpa [Monitor.init] using ho

/-- A grant the monitor holds after the events `pre` was minted by one of them (`UserMint`). -/
theorem grants_user (mc : MonitorConfig) (pre : List Event) (g : Grant)
    (h : g ∈ (pre.foldl Monitor.after (Monitor.init mc)).grants) : ∃ e' ∈ pre, UserMint e' g := by
  obtain ⟨-, hg, -⟩ := foldl_after (Monitor.init mc) pre
  rw [hg] at h
  simp only [Monitor.init, List.nil_append, List.mem_flatMap] at h
  obtain ⟨e', he', hm⟩ := h
  exact ⟨e', he', mints_user e' g hm⟩

/-- `childPath d n` lies directly inside `d` exactly when `n` is a plain file name: not empty,
without `/`, neither `.` nor `..`. -/
theorem isChildPath_childPath (d n : String) :
    isChildPath d (childPath d n) = true ↔
      (n.toList ≠ [] ∧ '/' ∉ n.toList ∧ n.toList ≠ ['.'] ∧ n.toList ≠ ['.', '.']) := by
  have hp : (d ++ "/").toList.isPrefixOf (childPath d n).toList = true := by
    simp [childPath, String.toList_append, List.isPrefixOf_iff_prefix]
  have hd : ((childPath d n).toList.drop (d ++ "/").toList.length) = n.toList := by
    simp [childPath, String.toList_append]
  simp only [isChildPath, hp, ite_true, hd]
  simp [and_assoc]

/-- **A folder listing happens only at the user's request** (task 14.22a). In every reachable
trace of every program, an issued `listDir g` names a grant minted earlier by a `UserMint` (for
the anchor folder: the command line, `cliGrant_named`), and it is logged as a read of the
folder. -/
theorem listDir_justified {α : Type} (mc : MonitorConfig) (p : App α) (c : Config)
    (hr : App.Reach mc p c) (pre post : List Event) (g : Grant)
    (he : c.trace = pre ++ Event.issue (Op.listDir g) :: post) :
    (∃ e' ∈ pre, UserMint e' g) ∧ (Event.issue (Op.listDir g)).files = [⟨.read, g.path⟩] :=
  ⟨grants_user mc pre g (List.contains_iff_mem.1 (Decision.need_allow (reach_issue_checked hr he))),
    rfl⟩

/-- **A read inside a folder happens only at the user's request** (task 14.22a). In every
reachable trace of every program, an issued `readChild g name` names a folder grant `g` minted
earlier by a `UserMint`, and a plain file name (`isChildPath_childPath`: no `/`, not `.` or
`..`), so the file read, `childPath g.path name`, lies directly inside the granted folder; the
log records exactly that file. -/
theorem readChild_justified {α : Type} (mc : MonitorConfig) (p : App α) (c : Config)
    (hr : App.Reach mc p c) (pre post : List Event) (g : Grant) (name : String) (cap : Nat)
    (kind : LimitKind)
    (he : c.trace = pre ++ Event.issue (Op.readChild g name cap kind) :: post) :
    (∃ e' ∈ pre, UserMint e' g) ∧ isChildPath g.path (childPath g.path name) = true ∧
    (name.toList ≠ [] ∧ '/' ∉ name.toList ∧ name.toList ≠ ['.'] ∧ name.toList ≠ ['.', '.']) ∧
    (Event.issue (Op.readChild g name cap kind)).files = [⟨.read, childPath g.path name⟩] := by
  have hc := Decision.need_allow (reach_issue_checked hr he)
  rw [Bool.and_eq_true] at hc
  exact ⟨grants_user mc pre g (List.contains_iff_mem.1 hc.1), hc.2,
    (isChildPath_childPath _ _).1 hc.2, rfl⟩

/-- **The Tcl stream is safe**: in every reachable trace of every program, no issued `tcl` or
`tclScript` operation contains `socket`, `open`, `exec`, `file` or `send` among its Tcl words
(`Tcl.wordsTokens`, `Tcl.scriptTokens`), nor a numeric backslash escape where Tcl would
evaluate it. (Every other event has no Tcl words.) -/
theorem tclStream_safe {α : Type} (mc : MonitorConfig) (p : App α) (c : Config)
    (hr : App.Reach mc p c) (e : Event) (he : e ∈ c.trace) :
    (∀ w ∈ e.tclTokens, w ∉ Tcl.forbidden) ∧ e.tclNumericEscape = false := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem he
  cases e with
  | issue o =>
    have hk := reach_issue_checked hr hsplit
    cases o
    case tcl ws =>
      have hc := Decision.need_allow hk
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
      exact ⟨fun w hw hf => hc.1 w hw (List.contains_iff_mem.2 hf), hc.2⟩
    case tclScript sc =>
      have hc := Decision.need_allow hk
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
      exact ⟨fun w hw hf => hc.1 w hw (List.contains_iff_mem.2 hf), hc.2⟩
    all_goals simp [Event.tclTokens, Event.tclNumericEscape, Op.tclTokens, Op.tclNumericEscape]
  | _ => simp [Event.tclTokens, Event.tclNumericEscape]

/-- The words of a `tcl` command are among its checked Tcl words. -/
theorem tcl_words_checked (ws : List String) (w : String) (h : w ∈ ws) :
    w ∈ (Event.issue (Op.tcl ws)).tclTokens := by
  simp [Event.tclTokens, Op.tclTokens, Tcl.wordsTokens, h]

/-- **The files-touched list is complete**: the monitor's log equals the file projection of
the trace (`Event.files`: reads, writes, folders created, metadata queries, startup fonts). -/
theorem filesTouched_eq_fsOps {α : Type} (mc : MonitorConfig) (p : App α) (c : Config)
    (hr : App.Reach mc p c) : c.mon.log = c.trace.flatMap Event.files := by
  rw [(reach_inv hr).1, (foldl_after _ _).2.2.2.2.2]
  rfl

/-- **Reading the log does not change it** (task 17.8): `Op.filesTouched` is passive, so it is
allowed in every state, has the `lifecycle` capability (not a file-system one), adds no entry
to the log and leaves the whole monitor as it was, whatever answer it returns. -/
theorem filesTouched_log_unchanged (s : Monitor) :
    Op.filesTouched.cap = .lifecycle ∧ Policy.check s Op.filesTouched = .allow ∧
    s.after (.issue Op.filesTouched) = s ∧ (∀ r, s.after (.ret Op.filesTouched r) = s) ∧
    Event.files (.issue Op.filesTouched) = [] ∧ ∀ r, Event.files (.ret Op.filesTouched r) = [] :=
  ⟨rfl, (passive_transparent _ rfl s).1, (passive_transparent _ rfl s).2.1,
    (passive_transparent _ rfl s).2.2, rfl, fun _ => rfl⟩

/-- The refusal count is the number of refusal events (17.4b asserts zero). -/
theorem refusals_eq {α : Type} (mc : MonitorConfig) (p : App α) (c : Config)
    (hr : App.Reach mc p c) : c.mon.refusals = (c.trace.map Event.refusals).sum := by
  rw [(reach_inv hr).1]
  suffices ∀ (s : Monitor) (l : List Event),
      (l.foldl Monitor.after s).refusals = s.refusals + (l.map Event.refusals).sum by
    simpa [Monitor.init] using this (Monitor.init mc) c.trace
  intro s l
  induction l generalizing s with
  | nil => simp
  | cons e es ih => simp [ih, Monitor.after, Nat.add_assoc]

/-- The capability of an event (a callback is `ui`). -/
def Event.cap : Event → Capability
  | .issue o | .ret o _ | .fail o _ | .refuse o _ => o.cap
  | .callback _ => .ui

/-- No event of any trace uses a camera. -/
theorem no_camera_trace (e : Event) : e.cap ≠ .camera := by
  cases e <;> simp [Event.cap, no_camera]

/-- No event of any trace uses a microphone. -/
theorem no_microphone_trace (e : Event) : e.cap ≠ .microphone := by
  cases e <;> simp [Event.cap, no_microphone]

/-- No event of any trace uses the network. -/
theorem no_network_trace (e : Event) : e.cap ≠ .network := by
  cases e <;> simp [Event.cap, no_network]

end SafePdf.Shell.Effect
