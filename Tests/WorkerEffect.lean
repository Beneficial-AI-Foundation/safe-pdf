import SafePdf.Shell.Worker.Startup
import SafePdf.Shell.Run

/-!
# The worker over the effect layer (task 17.2)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §5.

The worker's `App` programs (`Worker.Serve.serveLoop`, `Worker.Startup.startup`) run through
the interpreter `Run` with a test backend: stdin is a buffer of request frames, stdout a
buffer, the sandbox bindings are stubs (the real ones exist only in the `worker` and
`worker-probe` executables, which the `worker` and `worker-confinement` suites drive).

* **Serve loop**: the bytes written to stdout equal the frames of the pure answers
  (`Serve.answer`, the in-process calls) for open, info, text, render, a malformed payload
  and `quit`; nothing after `quit` is read; the CPU fence is re-armed once per decoded
  request; the exit status is 0. End of input gives 0, end of input inside a frame 1, an
  oversized header a `tooLong` answer and 2.
* **Trace**: every recorded event of the serve loop is `readStdin`, `writeStdout` or
  `selfArmCpu` (`worker_ops_stdio_only`, here on a run).
* **Test hooks**: the stall sleeps and the spin busy-loops at least the requested time.
* **Startup**: the operations come in the order environment check, font read, fences,
  confinement; a non-empty environment and a failing confinement are startup failures; the
  probe's control mode skips the sandbox; the monitor refuses the font read after
  confinement.
-/

namespace SafePdf.Tests.WorkerEffect

open SafePdf SafePdf.Shell SafePdf.Shell.Effect SafePdf.Shell.Worker

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL worker-effect: {what}"
  return 1

/-- A test backend: stdin from `input`, stdout into `out`, stub sandbox bindings (`env`
entries, `confine` failing with `confineErr`), re-arms counted in `arms`. -/
def backend (input : ByteArray) (out : IO.Ref IO.FS.Stream.Buffer) (arms : IO.Ref Nat)
    (env : Nat := 0) (confineErr : Option String := none) : IO Run.Backend := do
  let inp ← IO.mkRef ({ data := input } : IO.FS.Stream.Buffer)
  return { stdin := pure (IO.FS.Stream.ofBuffer inp), stdout := pure (IO.FS.Stream.ofBuffer out)
           envCount := pure env, fence := fun _ _ => pure "test fences"
           confine := match confineErr with
             | some e => throw (IO.userError e)
             | none => pure "test confinement"
           armCpu := arms.modify (· + 1) }

/-- The frames of `reqs` (every one encodable). -/
def frames (reqs : List Protocol.Request) : ByteArray :=
  reqs.foldl (fun acc r => acc ++ (Protocol.frameRequest {} r).getD ByteArray.empty)
    ByteArray.empty

/-- The bytes the worker should write for `reqs`: the frames of the pure answers. -/
def expectedOut (reqs : List Protocol.Request) : ByteArray :=
  (reqs.foldl (fun (st, acc) r =>
    let (st', resp) := Serve.answer st r {}
    (st', acc ++ Protocol.frameResponse {} resp)) (({} : Serve.State), ByteArray.empty)).2

/-- Runs the serve loop on `input` (recording the trace); the exit status, stdout, the number
of re-arms and the trace. -/
def serveOn (input : ByteArray) (stallMs spinMs : Nat := 0) :
    IO (UInt8 × ByteArray × Nat × Array String) := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let arms ← IO.mkRef 0
  let ctx ← Run.Ctx.new (← backend input out arms) {} (record := true)
  let code ← ctx.run (Serve.serveLoop {} stallMs spinMs Serve.serveFuel {})
  return (code, (← out.get).data, ← arms.get, (← ctx.state.get).trace)

/-- Whether a trace label is a serve-loop operation's event. -/
def serveLabel (l : String) : Bool :=
  ["readStdin", "writeStdout", "selfArmCpu", "monoNanos", "sleep"].any fun o =>
    l.startsWith s!"issue {o}" || l.startsWith s!"ret {o}"

/-- The serve-loop checks. -/
def serveChecks : IO Nat := do
  let pdf ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let reqs : List Protocol.Request :=
    [.openDoc pdf false, .info, .text 0 false, .render 0 1 0 none, .outline, .quit]
  let garbage := ByteArray.mk #[0, 0, 0, 2, 0xff, 0xfe]
  let malformed := match Protocol.decodeBody Protocol.request (ByteArray.mk #[0xff, 0xfe]) with
    | .error e => Protocol.frameResponse {} (.error .malformed (reprStr e))
    | .ok _ => ByteArray.empty
  let pre := reqs.take 4
  let post := reqs.drop 4
  let input := frames pre ++ garbage ++ frames post ++ frames [.info]
  let (code, out, arms, trace) ← serveOn input
  let want := expectedOut pre ++ malformed ++
    (expectedOut reqs).extract (expectedOut pre).size (expectedOut reqs).size
  let mut f := 0
  f := f + (← check "malformed payload rejected" (malformed.size > 0))
  f := f + (← check s!"serve: stdout is the pure answers ({out.size} vs {want.size} bytes)"
    (out.data == want.data))
  f := f + (← check s!"serve: exit 0 after quit ({code})" (code == 0))
  f := f + (← check s!"serve: one re-arm per decoded request ({arms})" (arms == reqs.length))
  f := f + (← check "serve: trace is stdio and the CPU fence only"
    (trace.size > 0 && trace.all serveLabel))
  -- End of input, inside a frame, an oversized header.
  let (c0, o0, _, _) ← serveOn ByteArray.empty
  f := f + (← check "eof: exit 0, nothing written" (c0 == 0 && o0.isEmpty))
  let (c1, o1, _, _) ← serveOn (ByteArray.mk #[0, 0])
  f := f + (← check "truncated header: exit 1" (c1 == 1 && o1.isEmpty))
  let (c1', _, _, _) ← serveOn (ByteArray.mk #[0, 0, 0, 9, 1, 2])
  f := f + (← check "truncated payload: exit 1" (c1' == 1))
  let (c2, o2, _, _) ← serveOn (ByteArray.mk #[0xff, 0xff, 0xff, 0xff])
  let tooLong := Protocol.decodeBody Protocol.response (o2.extract 4 o2.size)
  f := f + (← check "oversized header: exit 2 with a tooLong answer" (c2 == 2 && match tooLong with
    | .ok (.error .tooLong _) => true
    | _ => false))
  -- Test hooks: the stall and the spin take at least the time asked for, before a render.
  let hookIn := frames [.openDoc pdf false, .render 0 1 0 none]
  let t0 ← IO.monoMsNow
  discard <| serveOn hookIn (stallMs := 60)
  let t1 ← IO.monoMsNow
  discard <| serveOn hookIn (spinMs := 60)
  let t2 ← IO.monoMsNow
  f := f + (← check s!"stall hook sleeps ({t1 - t0} ms)" (t1 - t0 ≥ 60))
  f := f + (← check s!"spin hook spins ({t2 - t1} ms)" (t2 - t1 ≥ 60))
  return f

/-- Runs the startup with a stub sandbox; the result and the trace. -/
def startupWith (start : Protocol.StartConfig) (confined : Bool) (env : Nat)
    (confineErr : Option String) :
    IO (Except Startup.Failure Startup.Prepared × Array String) := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let arms ← IO.mkRef 0
  let ctx ← Run.Ctx.new (← backend ByteArray.empty out arms env confineErr) {} (record := true)
  let r ← ctx.run (Startup.startup start confined)
  return (r, (← ctx.state.get).trace)

/-- The issued operations of a trace, in order. -/
def issued (tr : Array String) : List String :=
  tr.toList.filterMap fun l => (l.dropPrefix? "issue ").map (·.toString)

/-- The startup checks. -/
def startupChecks : IO Nat := do
  let start : Protocol.StartConfig := { noSubst := true, memLimitMiB := 512, cpuLimitS := 20 }
  let mut f := 0
  let (r, tr) ← startupWith start true 0 none
  f := f + (← check s!"startup: order {issued tr}"
    (issued tr == ["selfEnvCount", "startupFonts", "selfFence", "selfConfine"]))
  f := f + (← check "startup: confined and fenced" (match r with
    | .ok p => p.mechanism == some "test confinement" && p.fences == some "test fences"
    | .error _ => false))
  let (r, tr) ← startupWith start true 2 none
  f := f + (← check "startup: non-empty environment refused before the font read"
    (issued tr == ["selfEnvCount"] && match r with
      | .error f => f.exitCode == 3
      | .ok _ => false))
  let (r, _) ← startupWith start true 0 (some "no sandbox here")
  f := f + (← check "startup: confinement failure exits 4" (match r with
    | .error f => f.exitCode == 4 && (f.message.splitOn "no sandbox here").length == 2
    | .ok _ => false))
  let (r, tr) ← startupWith start false 5 none
  f := f + (← check "startup: the probe's control mode skips the sandbox"
    (issued tr == ["startupFonts"] && match r with
      | .ok p => p.mechanism.isNone && p.fences.isNone
      | .error _ => false))
  -- The monitor: the font read is refused once the worker is confined.
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let arms ← IO.mkRef 0
  let ctx ← Run.Ctx.new (← backend ByteArray.empty out arms) {}
  let late : App Bool := do
    discard <| App.perform (Op.selfConfine)
    App.tryCatch (do discard <| App.perform (Op.startupFonts { noSubst := true }); pure true)
      fun _ => pure false
  f := f + (← check "monitor: font read after confinement refused" !(← ctx.run late))
  return f

/-- The suite. -/
def run : IO Nat := do
  return (← serveChecks) + (← startupChecks)

end SafePdf.Tests.WorkerEffect
