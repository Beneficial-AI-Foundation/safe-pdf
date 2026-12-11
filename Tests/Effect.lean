import SafePdf.Shell.Effect
import SafePdf.Shell.Run
import SafePdf.Shell.App.Menu
import SafePdf.Shell.Views.Signatures

/-!
# The effect layer (task 17.3)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §3–§5.

Small `App` programs run twice: through the interpreter `Run` (with a test backend: dialogs
answer fixed paths, Tcl answers the empty string, stdout goes to a buffer) recording its
trace, and through the model run `Effect.simulate` (a reachable configuration of
`App.Reach`, `simulate_reach`) with an oracle giving the same answers. The traces (as
`Event.label`s), the files-touched logs and the refusal counts must be equal, and the
monitor must allow and refuse what the policy says:

* **viewer-like**: open dialog → read; a write into the opened file is refused until a
  choice dialog confirms it; `realPath` of a granted file and a query of its folder are
  allowed, a query of `/etc` and a read through a forged grant are refused; a `tcl` command
  whose data says "open cancelled" passes, `file writable …` and `after 10 {exec ls}` are
  refused; a save dialog's answer with the dialog's extension added is writable; the font
  read passes before the event handler is installed and is refused after.
* **inspector-like**: command-line grants (only for paths on the command line), files
  directly inside an output folder writable, `out/../x` and `out/a/b` refused, stdout.
* **interpreter only**: references, `fork`/`await`, a 100 000-step loop (constant native
  stack), nested handlers, passive operations without recording.
* **anchor folders** (task 14.22a): a listing through a forged grant is refused, after the
  command-line grant of the folder a file directly inside is read (`Op.readChild`) and a
  sibling, a nested path and `..` are refused; `Views.Signatures.loadAnchors` and the
  inspector's `--anchor-dir` against `--anchor` and the golden verdict, the anchor limits.
* **files touched** (task 17.8): `Op.filesTouched` returns the interpreter's monitor log as it
  is at that point (recording or not), leaves it unchanged, and the viewer panel's rows
  (`Menu.panelRows`) have one row per entry.
-/

namespace SafePdf.Tests.Effect

open SafePdf SafePdf.Shell SafePdf.Shell.Effect

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL effect: {what}"
  return 1

/-- One operation. -/
abbrev perf {α : Type} (o : Op α) : App α := App.perform o

/-- The choice dialog of an overwrite. -/
def overwriteSpec : ChoiceSpec :=
  { title := "Save", msg := "Save into the opened file?", dflt := "overwrite",
    buttons := [("overwrite", "Overwrite"), ("cancel", "Cancel")], grantKey := "overwrite" }

/-- Runs `p`, catching its error into the result list. -/
def attempt (what : String) (p : App Unit) : App (List String) :=
  App.tryCatch (do p; pure [s!"{what} ok"]) fun _ => pure [s!"{what} refused"]

/-- **The viewer-like program.** -/
def viewerProg : App (List String) := do
  let some g ← perf (.askOpen { title := "Open PDF" }) | return ["cancelled"]
  let mut out : List String := []
  match ← perf (.readFile g 1000 .inputBytes) with
  | .ok b => out := out ++ [s!"read {b.size}"]
  | .error _ => out := out ++ ["read error"]
  out := out ++ (← attempt "write-unconfirmed" (perf (.writeFileAtomic g "x".toUTF8 false false)))
  let key ← perf (.askChoice overwriteSpec (some g))
  if key == "overwrite" then
    out := out ++ (← attempt "write-confirmed"
      (perf (.writeFileAtomic ⟨g.path, .confirmed⟩ "new".toUTF8 true true)))
  let real : String ← perf (.query .realPath g.path)
  let w : Bool ← perf (.query .writable (parentOf real))
  out := out ++ [s!"folder writable {w}"]
  out := out ++ (← attempt "query-etc" (discard <| perf (.query .pathExists "/etc")))
  out := out ++ (← attempt "forged-read"
    (discard <| perf (.readFile ⟨"/etc/hostname", .cli⟩ 100 .inputBytes)))
  out := out ++ (← attempt "tcl-data"
    (discard <| perf (.tcl [".status", "configure", "-text", "open cancelled"])))
  out := out ++ (← attempt "tcl-file" (discard <| perf (.tcl ["file", "writable", g.path])))
  out := out ++ (← attempt "tcl-after-exec" (discard <| perf (.tclScript "after 10 {exec ls}")))
  match ← perf (.askSave { title := "Save As", ext := some "pdf" }) with
  | some sg =>
    out := out ++ (← attempt "save-as"
      (perf (.writeFile ⟨withExt sg.path "pdf", .saveDialog⟩ "saved".toUTF8)))
  | none => out := out ++ ["save cancelled"]
  out := out ++ (← attempt "fonts-startup" (discard <| perf (.startupFonts { noSubst := true })))
  perf (.uiSetHandler fun _ => pure ())
  out := out ++ (← attempt "fonts-late" (discard <| perf (.startupFonts { noSubst := true })))
  return out

/-- What `viewerProg` must answer. -/
def viewerExpected : List String :=
  ["read 8", "write-unconfirmed refused", "write-confirmed ok", "folder writable true",
   "query-etc refused", "forged-read refused", "tcl-data ok", "tcl-file refused",
   "tcl-after-exec refused", "save-as ok", "fonts-startup ok", "fonts-late refused"]

/-- **The inspector-like program** (`input`, output folder `outDir`). -/
def inspectorProg (input outDir : String) : App (List String) := do
  let mut out : List String := []
  let g ← perf (.cliGrant input false)
  match ← perf (.readFile g 1000 .inputBytes) with
  | .ok b => out := out ++ [s!"read {b.size}"]
  | .error _ => out := out ++ ["read error"]
  let d ← perf (.cliGrant outDir true)
  perf (.createDirAll d)
  out := out ++ (← attempt "child" (perf (.writeFile ⟨outDir ++ "/page-1.svg", .cliOutput⟩
    "<svg/>".toUTF8)))
  out := out ++ (← attempt "dotdot" (perf (.writeFile ⟨outDir ++ "/../evil", .cliOutput⟩
    "x".toUTF8)))
  out := out ++ (← attempt "nested" (perf (.writeFile ⟨outDir ++ "/a/b", .cliOutput⟩
    "x".toUTF8)))
  out := out ++ (← attempt "input-write" (perf (.writeFile g "x".toUTF8)))
  out := out ++ (← attempt "foreign" (discard <| perf (.cliGrant "/etc/hostname" false)))
  perf (.writeStdout "hello\n".toUTF8 true)
  return out

/-- What `inspectorProg` must answer. -/
def inspectorExpected : List String :=
  ["read 8", "child ok", "dotdot refused", "nested refused", "input-write refused",
   "foreign refused"]

/-- The bytes of the test document. -/
def docBytes (_ : Unit) : ByteArray := "%PDF-1.4".toUTF8

/-- The model's oracle: the answers the test backend and the file system give. -/
def oracle (openPath savePath real : String) : Oracle where
  answer := fun {β} (o : Op β) => match o with
    | .askOpen _ => .ok (some ⟨openPath, .openDialog⟩)
    | .askSave _ => .ok (some ⟨savePath, .saveDialog⟩)
    | .askChoice spec _ => .ok spec.grantKey
    | .readFile .. => .ok (.ok (docBytes ()))
    | .writeFile .. | .writeFileAtomic .. | .createDirAll _ => .ok ()
    | .query .realPath _ => .ok real
    | .query .writable _ | .query .pathExists _ | .query .isDir _ => .ok true
    | .tcl _ | .tclScript _ => .ok ""
    | .startupFonts _ => .ok []
    | .uiSetHandler _ => .ok ()
    | .cliGrant p out => .ok ⟨p, if out then .cliOutput else .cli⟩
    | .writeStdout .. => .ok ()
    | _ => .error (IO.userError "oracle: no answer")

/-- The test backend: fixed dialog answers, Tcl answers the empty string, stdout to `buf`. -/
def backend (openPath savePath : String) (buf : IO.Ref IO.FS.Stream.Buffer) : Run.Backend :=
  { askOpen := fun _ => pure openPath, askSave := fun _ => pure savePath,
    askChoice := fun spec => pure spec.grantKey, tclEval := fun _ => pure "",
    setEmitHandler := fun _ => pure (), stdout := pure (IO.FS.Stream.ofBuffer buf) }

/-- Runs `p` through the interpreter (recording) and through the model; compares. -/
def compare (name : String) (cfg : MonitorConfig) (b : Run.Backend) (o : Oracle)
    (p : App (List String)) (expected : List String) : IO Nat := do
  let ctx ← Run.Ctx.new b cfg (record := true)
  let res ← ctx.run p
  let st ← ctx.state.get
  let (m, tr, t) := simulate o 10000 (Monitor.init cfg) [] (.run p .done)
  let finished := match t with
    | .run (.pure _) .done => true
    | _ => false
  let labels := tr.map Event.label
  let mut f := 0
  f := f + (← check s!"{name}: result {res}" (res == expected))
  f := f + (← check s!"{name}: model run finished" finished)
  if st.trace.toList != labels then
    IO.println s!"  run:   {st.trace.toList}\n  model: {labels}"
  f := f + (← check s!"{name}: traces equal" (st.trace.toList == labels))
  f := f + (← check s!"{name}: logs equal" (st.mon.log == m.log))
  f := f + (← check s!"{name}: log is the file projection" (m.log == tr.flatMap Event.files))
  f := f + (← check s!"{name}: refusals equal ({st.mon.refusals})"
    (st.mon.refusals == m.refusals && m.refusals == (tr.map Event.refusals).sum))
  return f

/-- The viewer-like comparison. -/
def viewerChecks (dir : System.FilePath) : IO Nat := do
  let openPath := (dir / "doc.pdf").toString
  IO.FS.writeBinFile openPath (docBytes ())
  let real := (← IO.FS.realPath openPath).toString
  let savePath := (dir / "saved").toString
  let buf ← IO.mkRef {}
  let mut f ← compare "viewer" {} (backend openPath savePath buf) (oracle openPath savePath real)
    viewerProg viewerExpected
  f := f + (← check "viewer: confirmed write landed"
    ((← IO.FS.readBinFile openPath).data == "new".toUTF8.data))
  f := f + (← check "viewer: save-as wrote NAME.pdf"
    ((← IO.FS.readBinFile (savePath ++ ".pdf")).data == "saved".toUTF8.data))
  return f

/-- The inspector-like comparison. -/
def inspectorChecks (dir : System.FilePath) : IO Nat := do
  let input := (dir / "in.pdf").toString
  IO.FS.writeBinFile input (docBytes ())
  let outDir := (dir / "out").toString
  let buf ← IO.mkRef {}
  let cfg : MonitorConfig := { args := [input, s!"--svg-dir={outDir}"], cliOutputs := true }
  let mut f ← compare "inspector" cfg (backend "" "" buf) (oracle "" "" "")
    (inspectorProg input outDir) inspectorExpected
  f := f + (← check "inspector: child written"
    ((← IO.FS.readBinFile (outDir ++ "/page-1.svg")).data == "<svg/>".toUTF8.data))
  f := f + (← check "inspector: no evil file" !(← System.FilePath.pathExists (dir / "evil")))
  f := f + (← check "inspector: stdout"
    ((← buf.get).data.data == "hello\n".toUTF8.data))
  -- Without `cliOutputs` (the viewer's configuration) no command-line grant is writable.
  let ctx ← Run.Ctx.new Run.Backend.default { args := [outDir] }
  let r ← ctx.run (App.tryCatch (do discard <| perf (.cliGrant outDir true); pure true)
    fun _ => pure false)
  f := f + (← check "viewer config: no writable command-line grant" (!r))
  return f

/-- A loop of `n` steps in `App` (a `for` over a range). -/
def countLoop (n : Nat) : App Nat := do
  let r ← perf (.newRef 0)
  for _ in [0:n] do
    perf (.modifyGetRef r fun x => ((), x + 1))
  perf (.getRef r)

/-- Interpreter-only checks: references, tasks, a long loop, nested handlers. -/
def runChecks : IO Nat := do
  let mut f := 0
  let ctx ← Run.Ctx.new Run.Backend.default {}
  f := f + (← check "long loop" ((← ctx.run (countLoop 100000)) == 100000))
  let forked : App Nat := do
    let t ← perf (.fork (App.lazy fun _ => (List.range 1000).foldl (· + ·) 0) true)
    match ← perf (.await t) with
    | .ok v => pure v
    | .error _ => pure 0
  f := f + (← check "fork/await" ((← ctx.run forked) == 499500))
  let nested : App String :=
    App.tryCatch (App.tryCatch (App.throw (IO.userError "inner")) fun e =>
        App.throw (IO.userError s!"outer({e})")) fun e => pure (toString e)
  f := f + (← check "nested handlers" ((← ctx.run nested) == "outer(inner)"))
  let fin : App (List String) := do
    let r ← perf (.newRef ([] : List String))
    try
      try
        discard <| perf (.readFile ⟨"/nonexistent", .cli⟩ 1 .inputBytes)
      finally
        perf (.modifyGetRef r fun l => ((), l ++ ["finally"]))
    catch _ => perf (.modifyGetRef r fun l => ((), l ++ ["caught"]))
    perf (.getRef r)
  f := f + (← check "try/finally" ((← ctx.run fin) == ["finally", "caught"]))
  -- Task 14.10a: the wall clock (`Op.wallSeconds`, capability `clock`, passive): after
  -- 2026-01-01 and within a second of the system's clock.
  let wall ← ctx.run (perf .wallSeconds)
  let sys := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  f := f + (← check s!"wallSeconds {wall}" (wall > 1767225600 && (sys - wall).natAbs ≤ 1))
  f := f + (← check "wallSeconds: clock, passive"
    ((Op.wallSeconds).cap == .clock && (Op.wallSeconds).passive))
  f := f + (← check "one refusal counted" ((← ctx.state.get).mon.refusals == 1))
  f := f + (← check "nothing recorded without record" ((← ctx.state.get).trace.isEmpty))
  return f

/-- `Op.filesTouched` in a run with and without recording (task 17.8): after an open dialog,
a read and a query it returns exactly the monitor's log so far (the read and the query), a
second call returns the same log, and the panel renders one row per entry. -/
def filesTouchedChecks (dir : System.FilePath) : IO Nat := do
  let openPath := (dir / "ft.pdf").toString
  IO.FS.writeBinFile openPath (docBytes ())
  let prog : App (List FileEntry × List FileEntry) := do
    let some g ← perf (.askOpen { title := "Open PDF" }) | return ([], [])
    discard <| perf (.readFile g 1000 .inputBytes)
    discard <| perf (.query .pathExists g.path)
    let a ← perf .filesTouched
    let b ← perf .filesTouched
    return (a, b)
  let mut f := 0
  for record in [false, true] do
    let buf ← IO.mkRef {}
    let ctx ← Run.Ctx.new (backend openPath "" buf) {} record
    let (a, b) ← ctx.run prog
    let log := (← ctx.state.get).mon.log
    f := f + (← check s!"filesTouched (record {record}): the log so far"
      (a == [⟨.read, openPath⟩, ⟨.query, openPath⟩]))
    f := f + (← check s!"filesTouched (record {record}): unchanged" (b == a && log == a))
    f := f + (← check s!"filesTouched (record {record}): one panel row per entry"
      ((App.Menu.panelRows a).length == a.length &&
        (App.Menu.panelRows a).all (·.endsWith openPath)))
  -- The model agrees: the call is passive and leaves the log alone.
  let o : Oracle := { answer := fun {β} (op : Op β) => match op with
    | .askOpen _ => .ok (some ⟨openPath, .openDialog⟩)
    | .readFile .. => .ok (.ok (docBytes ()))
    | .query .pathExists _ => .ok true
    | .filesTouched => .ok []
    | _ => .error (IO.userError "oracle: no answer") }
  let (m, tr, _) := simulate o 10000 (Monitor.init {}) [] (.run prog .done)
  f := f + (← check "filesTouched: model log" (m.log == [⟨.read, openPath⟩, ⟨.query, openPath⟩]
    && m.log == tr.flatMap Event.files && m.refusals == 0))
  return f

/-! ## Anchor folders (task 14.22a): `Op.listDir`, `Op.readChild`, `Views.Signatures.loadAnchors` -/

/-- **The folder program** (anchor folder `dir`, a file `sibling` next to it): a listing through
a forged grant is refused; after the command-line grant the listing has the regular files only
(sorted here); a file directly inside is read; a sibling (`../`), a nested path, `..` and a read
of a child through a forged file grant are refused; so is a listing of the sibling's folder. -/
def dirProg (dir sibling : String) : App (List String) := do
  let mut out : List String := []
  out := out ++ (← attempt "list-forged" (discard <| perf (.listDir ⟨dir, .cli⟩)))
  let g ← perf (.cliGrant dir false)
  let names ← perf (.listDir g)
  out := out ++ [s!"list {names.mergeSort (fun a b => decide (a ≤ b))}"]
  match ← perf (.readChild g "a.pem" 100 .inputBytes) with
  | .ok b => out := out ++ [s!"child {b.size}"]
  | .error _ => out := out ++ ["child error"]
  out := out ++ (← attempt "sibling"
    (discard <| perf (.readChild g s!"../{(sibling : System.FilePath).fileName.getD ""}" 100
      .inputBytes)))
  out := out ++ (← attempt "nested" (discard <| perf (.readChild g "sub/x.pem" 100 .inputBytes)))
  out := out ++ (← attempt "dotdot" (discard <| perf (.readChild g ".." 100 .inputBytes)))
  out := out ++ (← attempt "child-forged"
    (discard <| perf (.readFile ⟨childPath dir "a.pem", .cli⟩ 100 .inputBytes)))
  out := out ++ (← attempt "sibling-forged"
    (discard <| perf (.readFile ⟨sibling, .cli⟩ 100 .inputBytes)))
  out := out ++ (← attempt "list-parent" (discard <| perf (.listDir ⟨parentOf dir, .cli⟩)))
  return out

/-- What `dirProg` must answer. -/
def dirExpected : List String :=
  ["list-forged refused", "list [a.pem, b.der, notes.txt]", "child 5", "sibling refused",
   "nested refused", "dotdot refused", "child-forged refused", "sibling-forged refused",
   "list-parent refused"]

/-- Base64 (with padding), for the PEM fixture. -/
def b64 (b : ByteArray) : String := Id.run do
  let tbl := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let ch (n : Nat) : Char := tbl.getD (n % 64) '='
  let mut out := ""
  let mut i := 0
  while i < b.size do
    let x0 := (b.get! i).toNat
    let x1 := if i + 1 < b.size then (b.get! (i + 1)).toNat else 0
    let x2 := if i + 2 < b.size then (b.get! (i + 2)).toNat else 0
    let n := x0 * 65536 + x1 * 256 + x2
    out := out.push (ch (n / 262144)) |>.push (ch (n / 4096))
    out := out.push (if i + 1 < b.size then ch (n / 64) else '=')
    out := out.push (if i + 2 < b.size then ch n else '=')
    i := i + 3
  return out

#guard b64 "Man".toUTF8 == "TWFu" && b64 "Ma".toUTF8 == "TWE=" && b64 "M".toUTF8 == "TQ=="

/-- A PEM certificate file of `der`, 64 characters a line. -/
def pemOf (der : ByteArray) : String :=
  let s := b64 der
  let lines := (List.range ((s.length + 63) / 64)).map fun k => (s.drop (64 * k)).take 64
  "-----BEGIN CERTIFICATE-----\n" ++ "\n".intercalate (lines.map (·.toString)) ++
    "\n-----END CERTIFICATE-----\n"

/-- The golden signature fixture the inspector runs on. -/
def sigFixture : String := "Tests/golden/sig/rsa2048-pkcs1-sha256-cades.pdf"

/-- Runs the built inspector with `SAFEPDF_NOW` (the golden time); exit code, stdout, stderr. -/
def inspectBin (args : List String) : IO (UInt32 × String × String) := do
  let r ← IO.Process.output { cmd := ".lake/build/bin/inspect", args := args.toArray,
                              env := #[("SAFEPDF_NOW", some "1796472000")] }
  return (r.exitCode, r.stdout, r.stderr)

/-- Anchor folders: the monitor rules on `listDir`/`readChild` (interpreter and model agree);
`loadAnchors` on a folder with the golden root as DER and PEM, a text file and a folder named
like a certificate (both ignored) gives the same certificates as the two files named with
`--anchor`, logs the folder and the two files in name order, refuses nothing; over the
certificate or byte limit it keeps the first and says so; the inspector's `signatures` view
with `--anchor-dir` prints what it prints with the two files, which is the golden verdict with
two anchors instead of one. -/
def dirChecks (dir : System.FilePath) : IO Nat := do
  let mut f := 0
  -- The monitor rules.
  let ad := (dir / "anchors").toString
  IO.FS.createDirAll (ad ++ "/sub")
  IO.FS.writeFile (ad ++ "/a.pem") "hello"
  IO.FS.writeFile (ad ++ "/b.der") "x"
  IO.FS.writeFile (ad ++ "/notes.txt") "notes"
  let sibling := (dir / "secret.pem").toString
  IO.FS.writeFile sibling "secret"
  let o : Oracle := { answer := fun {β} (op : Op β) => match op with
    | .cliGrant p out => .ok ⟨p, if out then .cliOutput else .cli⟩
    | .listDir _ => .ok ["a.pem", "b.der", "notes.txt"]
    | .readChild .. => .ok (.ok "hello".toUTF8)
    | _ => .error (IO.userError "oracle: no answer") }
  let buf ← IO.mkRef {}
  f := f + (← compare "anchor-dir" { args := [s!"--anchor-dir={ad}"] } (backend "" "" buf) o
    (dirProg ad sibling) dirExpected)
  f := f + (← check "listDir, readChild: fsRead, not passive"
    ((Op.listDir ⟨ad, .cli⟩).cap == .fsRead && !(Op.listDir ⟨ad, .cli⟩).passive &&
      (Op.readChild ⟨ad, .cli⟩ "a" 1 .inputBytes).cap == .fsRead))
  -- `loadAnchors` on a real folder.
  let root ← IO.FS.readBinFile "Tests/golden/sig/root.der"
  let cd := (dir / "certs").toString
  IO.FS.createDirAll (cd ++ "/sub.pem")
  IO.FS.writeBinFile (cd ++ "/root.der") root
  IO.FS.writeFile (cd ++ "/root.PEM") (pemOf root)
  IO.FS.writeFile (cd ++ "/readme.txt") "not a certificate"
  let load (lim : Limits) (files dirs : List String) :
      IO (List ByteArray × List String × Run.RunState) := do
    let args := files.map (s!"--anchor={·}") ++ dirs.map (s!"--anchor-dir={·}")
    let ctx ← Run.Ctx.new Run.Backend.default { args } (record := true)
    let (cs, notes) ← ctx.run (Views.Signatures.loadAnchors lim files dirs)
    return (cs, notes, ← ctx.state.get)
  let same (a b : List ByteArray) : Bool := a.map (·.data) == b.map (·.data)
  let (cs, notes, st) ← load Limits.default [] [cd]
  f := f + (← check s!"loadAnchors dir: two certificates ({cs.length}), no note {notes}"
    (same cs [root, root] && notes.isEmpty && st.mon.refusals == 0))
  f := f + (← check s!"loadAnchors dir: log {reprStr st.mon.log}"
    (st.mon.log == [⟨.read, cd⟩, ⟨.read, cd ++ "/root.PEM"⟩, ⟨.read, cd ++ "/root.der"⟩]))
  let (cs2, notes2, _) ← load Limits.default [cd ++ "/root.PEM", cd ++ "/root.der"] []
  f := f + (← check "loadAnchors: the folder = its files with --anchor"
    (same cs cs2 && notes2.isEmpty))
  let (cs3, notes3, _) ← load { Limits.default with maxSigAnchors := 1 } [] [cd]
  f := f + (← check s!"loadAnchors: over the count limit keeps the first ({notes3})"
    (same cs3 [root] && notes3.length == 1 && notes3.all (·.contains "over the anchor limit")))
  let (cs4, notes4, st4) ← load { Limits.default with maxSigAnchorBytes := root.size + 1 }
    [(dir / "nofile.der").toString] [cd, ad]
  f := f + (← check s!"loadAnchors: over the byte limit keeps the first ({notes4})"
    (same cs4 [root] && notes4.length == 2 &&
      (notes4.headD "").startsWith (dir / "nofile.der").toString &&
      ((notes4.getD 1 "").contains "over the anchor limit")))
  f := f + (← check s!"loadAnchors: nothing read after the limit {reprStr st4.mon.log}"
    (!(st4.mon.log.any (·.path.startsWith ad)) && st4.mon.refusals == 0))
  let (cs5, notes5, _) ← load Limits.default [] [(dir / "missing").toString]
  f := f + (← check s!"loadAnchors: a missing folder is a note ({notes5})"
    (cs5.isEmpty && notes5.length == 1))
  -- The inspector, `--anchor-dir` against `--anchor` and the golden verdict.
  if !(← System.FilePath.pathExists ".lake/build/bin/inspect") then
    f := f + (← check "inspector executable at .lake/build/bin/inspect (run `lake build`)" false)
    return f
  let (c1, o1, e1) ← inspectBin [s!"--anchor-dir={cd}", "--view", "signatures", sigFixture]
  let (c2, o2, e2) ← inspectBin [s!"--anchor={cd}/root.PEM", s!"--anchor={cd}/root.der",
    "--view", "signatures", sigFixture]
  let golden ← IO.FS.readFile (sigFixture ++ ".expected")
  f := f + (← check s!"inspect --anchor-dir: exit {c1}, stderr {e1}" (c1 == 0 && e1.isEmpty))
  f := f + (← check s!"inspect --anchor-dir = two --anchor files (exit {c2}, {e2})"
    (c2 == 0 && o1 == o2))
  f := f + (← check "inspect --anchor-dir: the golden verdict with 2 anchors"
    (o1 == golden.replace "anchors:    1\n" "anchors:    2\n" && (o1.splitOn "anchors:    2\n").length == 2 &&
      o1.contains "chain:        trusted"))
  return f

/-- The suite. -/
def run : IO Nat := do
  let dir ← IO.FS.createTempDir
  try
    return (← viewerChecks dir) + (← inspectorChecks dir) + (← runChecks) +
      (← filesTouchedChecks dir) + (← dirChecks dir)
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end SafePdf.Tests.Effect
