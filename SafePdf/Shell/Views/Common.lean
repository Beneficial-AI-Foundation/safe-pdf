import SafePdf
import SafePdf.Shell.Effect

/-!
# Inspector view interface (unverified shell, Plan.md §6 MVP / visibility track)

Shared types of the inspector: the per-run `Config`, the per-file `Input` handed to every
view, and the `View` record that the registry in `SafePdf.Shell.Inspect` lists. A later phase
adds a view (`objects`, `xref`, `streams`, `pages`, `svg`, ...) by writing one module under
`SafePdf/Shell/Views/` and adding one entry to `Inspect.views`.

Also holds the small rendering helpers views share: readable `Error` text, millisecond
formatting and hand-rolled JSON string escaping (no Lake dependency, no `Lean` import).

**Effects** (task 17.4c, Plan.md §6 "Phase 17 — Capability theorems"): a view is an
`Effect.App` program, run by the interpreter (`SafePdf.Shell.Run`) under the reference
monitor. `SafePdf.Shell.Cli` has the operations views use: stdout/stderr, the inspector's
environment variables, the clock for timings, and writes to the output paths named by
`SAFEPDF_RASTER_DIR`, `SAFEPDF_SVG_DIR` and `SAFEPDF_STREAM_OUT`, each through a writable
command-line grant (`Op.cliGrant path true`; a file directly inside a granted folder is
writable through `childGrant`).
-/

namespace SafePdf.Shell

/-- Options that apply to every view in one inspector run. -/
structure Config where
  /-- Emit machine-readable JSON instead of text (views that support it). -/
  json : Bool := false
  /-- Views that deduplicate (e.g. `objects`) show every occurrence instead. -/
  all : Bool := false
  /-- Resource limits passed to the parser. -/
  limits : Limits := Limits.default
  /-- Substitute fonts for non-embedded fonts, read once at startup for the views that ask
  (`View.fonts`; `Fonts.substFontsApp`). -/
  subst : SafePdf.Core.Raster.Subst.SubstFonts := {}
  /-- Trust-anchor files for the `signatures` view (`--anchor=FILE`, repeatable, in order;
  each read through its command-line grant, task 14.12b). -/
  anchors : List String := []
  /-- Trust-anchor folders for the `signatures` view (`--anchor-dir=DIR`, repeatable, in order;
  the certificate files directly inside, task 14.22a, `Signatures.loadAnchors`). -/
  anchorDirs : List String := []

/-- Everything the inspector knows about one input file when it runs a view. -/
structure Input where
  /-- The path as given on the command line. -/
  path : String
  /-- File size in bytes, from the file system metadata. -/
  size : Nat
  /-- The file contents. Empty when the file was not read because it exceeds
  `Limits.maxInputBytes`; then `result` is `.error (.limitExceeded .inputBytes)`. -/
  bytes : ByteArray
  /-- Result of `SafePdf.parseWith`. -/
  result : Except Error Document
  /-- Wall-clock time spent in the parser, in nanoseconds. -/
  parseNanos : Nat

/-- An inspector view: a named way of printing one input. -/
structure View where
  /-- Name used on the command line. -/
  name : String
  /-- One-line description for `--list-views`. -/
  description : String
  /-- Whether the view renders glyphs and needs the substitute fonts (`Config.subst`), which
  the inspector reads at startup, before any input file. -/
  fonts : Bool := false
  /-- Print the view for one input (an effect-layer program). -/
  run : Config → Input → Effect.App Unit

/-- Human-readable name of a resource limit. -/
def renderLimitKind : LimitKind → String
  | .inputBytes => "input size"
  | .decodedStreamBytes => "decoded stream size"
  | .decodedTotalBytes => "total decoded size"
  | .imagePixels => "image pixels"
  | .objectDepth => "object nesting depth"
  | .objects => "object count"
  | .xobjectDepth => "XObject nesting depth"
  | .gstateDepth => "graphics-state nesting depth"
  | .opsPerPage => "operators per page"
  | .revisions => "xref revision count"
  | .filters => "filters per stream"
  | .fontGlyphs => "glyphs per font program"
  | .fontSubrs => "subroutine index per font program"
  | .fontDicts => "Font DICTs per CFF font program"
  | .renderWork => "render work per page"

/-- Human-readable rendering of a core `Error`. -/
def renderError : Error → String
  | .malformed off msg => s!"malformed input at byte {off}: {msg}"
  | .limitExceeded k => s!"resource limit exceeded: {renderLimitKind k}"
  | .unsupported what => s!"unsupported: {what}"
  | .cycle off what => s!"reference cycle at byte {off}: {what}"
  | .encryption what => s!"encryption: {what}"

/-- Left-pad `s` with `c` to at least `n` characters. -/
def padLeft (n : Nat) (c : Char) (s : String) : String :=
  String.ofList (List.replicate (n - s.length) c) ++ s

/-- Format nanoseconds as milliseconds with three decimals, e.g. `0.012`. -/
def formatMs (nanos : Nat) : String :=
  s!"{nanos / 1000000}.{padLeft 3 '0' (toString ((nanos / 1000) % 1000))}"

/-- Lowercase hex digit. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- The `\uXXXX` escape of a code unit below `0x10000` (four lowercase hex digits). -/
def jsonUnicodeEscape (n : Nat) : String :=
  "\\u" ++ (hexDigit (n / 4096 % 16)).toString ++ (hexDigit (n / 256 % 16)).toString ++
    (hexDigit (n / 16 % 16)).toString ++ (hexDigit (n % 16)).toString

/-- Escape one character for a JSON string literal.  Every control character below `0x20`
(RFC 8259) is escaped; so are DEL, U+0085 NEL, U+2028 and U+2029, which many line splitters
(Python `str.splitlines`, JavaScript pre-ES2019 sources) treat as line breaks, so a JSON
object stays on one physical line for any reader. -/
def jsonEscapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | c =>
    let n := c.toNat
    if n < 0x20 || n == 0x7f || n == 0x85 || n == 0x2028 || n == 0x2029 then jsonUnicodeEscape n
    else c.toString

/-- A JSON string literal (with quotes) for `s`. -/
def jsonString (s : String) : String :=
  "\"" ++ String.join (s.toList.map jsonEscapeChar) ++ "\""

/-- A single-line JSON object from already-rendered `(key, value)` pairs. -/
def jsonObject (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => jsonString k ++ ": " ++ v) ++ "}"

end SafePdf.Shell

namespace SafePdf.Shell.Cli

open SafePdf.Shell.Effect

/-- Write `s` to stdout (`IO.print`). -/
def print (s : String) : App Unit := App.perform (.writeStdout s.toUTF8 false)

/-- Write `s` and a newline to stdout (`IO.println`). -/
def println (s : String) : App Unit := print (s.push '\n')

/-- Write `s` and a newline to stderr (`IO.eprintln`). -/
def eprintln (s : String) : App Unit := App.perform (.writeStderr (s.push '\n').toUTF8 false)

/-- An environment variable of the fixed set (`Effect.EnvKey`). -/
def env (k : EnvKey) : App (Option String) := App.perform (.getEnv k)

/-- Monotonic time in nanoseconds. -/
def nanos : App Nat := App.perform .monoNanos

/-- Time a pure computation: `f ()` is evaluated when the program reaches it (`App.lazy`),
between the two clock reads. -/
def timed {α : Type} (f : Unit → α) : App (α × Nat) := do
  let t0 ← nanos
  let a ← App.lazy f
  let t1 ← nanos
  pure (a, t1 - t0)

/-- The writable grant of an output path named by an inspector output variable (the monitor
allows it only for a value just read from `SAFEPDF_RASTER_DIR`, `SAFEPDF_SVG_DIR` or
`SAFEPDF_STREAM_OUT`, or a path on the command line). -/
def outputGrant (path : String) : App Grant := App.perform (.cliGrant path true)

/-- The grant of the file `name` directly inside the granted output folder `dir` (writable by
`Monitor.canWrite` because `dir` is a command-line output). -/
def childGrant (dir : Grant) (name : String) : Grant :=
  ⟨((dir.path : System.FilePath) / name).toString, .cliOutput⟩

/-- Write `bytes` to the grant's file. -/
def writeFile (g : Grant) (bytes : ByteArray) : App Unit := App.perform (.writeFile g bytes)

/-- Create the grant's folder and its parents. -/
def createDirAll (g : Grant) : App Unit := App.perform (.createDirAll g)

end SafePdf.Shell.Cli
