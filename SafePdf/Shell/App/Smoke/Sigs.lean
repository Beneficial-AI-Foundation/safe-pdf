import SafePdf.Shell.App.Smoke.Panels

/-!
# Viewer smoke driver: the signature bar and details panel (task 14.10a)

Plan.md §6 Phase 14 ("Signature verification") and §6 "Phase 17 — Capability theorems" (ledger
Decisions 17.1 §8: test drivers live only in `viewer-test`). The step of
`SAFEPDF_VIEWER_SMOKE_MODE=sigs` (`scripts/viewer-smoke.sh`, case `14.10a signatures`): it walks
through the files named in `order.txt` of the output directory (the first one is the file of the
command line, the others are opened through the open dialog), waits for each document's
signature verdicts from the document worker and writes what the window shows into `sigs.txt`:
the badge (packed or not, its kind and text), the status the viewer holds, the details panel
opened with the bar's button (its window state and text). A file named `stall.pdf` is opened
with workers that sleep ten minutes before `verifySigs` (`Worker.TestHooks`, `--test-stall-on`):
no badge while the verification runs, then "not verified (the document took too long …)" after
the deadline, with the window responsive (a 10 ms Tcl heartbeat's largest gap).
-/

namespace SafePdf.Shell.App.Viewer.Smoke

open SafePdf.Shell

/-- The name of a badge kind in `sigs.txt`. -/
def kindName : Sigs.Kind → String
  | .valid => "valid" | .changed => "changed" | .notTrusted => "notTrusted"
  | .unsupported => "unsupported" | .invalid => "invalid" | .notVerified => "notVerified"

/-- The name of a signature status in `sigs.txt`. -/
def knownName : Sigs.Known → String
  | .idle => "idle" | .pending => "pending"
  | .verdicts vs => s!"verdicts {vs.length}"
  | .notVerified _ => "notVerified"

/-- Smoke steps of the signature bar (`SAFEPDF_VIEWER_SMOKE_MODE=sigs`, task 14.10a; see the
module doc). Lines of `sigs.txt` per file `NAME`: `NAME: packed P kind K sigs S`,
`NAME-badge: TEXT`, `NAME-panel: STATE`, `NAME-text: LINES` (the panel's text, lines joined by
` | `); for `stall` also `stall-pending: …` right after the open and `stall-elapsed-ms`,
`stall-timeouts`, `stall-max-gap-ms`. -/
def smokeSigs (st : IO.Ref State) (dir : String) : IO Unit := do
  let file : System.FilePath := (dir : System.FilePath) / "sigs.txt"
  let append (l : String) : IO Unit := do
    let old ← try IO.FS.readFile file catch _ => pure ""
    IO.FS.writeFile file (old ++ l ++ "\n")
  let s ← st.get
  st.modify ({ · with smokeStep := s.smokeStep + 1 })
  let next (ms : Nat) : IO Unit := discard <| run ["after", toString ms, "::safepdf::emit smoke"]
  let finish : IO Unit := do
    append "done"
    discard <| run ["destroy", "."]
  let some ses := s.worker | do
    append "error: no worker session"
    finish
  let order := ((← IO.FS.readFile ((dir : System.FilePath) / "order.txt")).splitOn "\n").filterMap
    fun l => let l := l.trimAscii.toString; if l.isEmpty then none else some l
  let scale ← smokeTimeScale
  let nowMs : IO Nat := return (← IO.monoNanosNow) / 1000000
  let phase ← Run.Tk.eval "expr {[info exists ::safepdf::sgPhase] ? $::safepdf::sgPhase : 0}"
  let k := phase.toNat?.getD 0
  let some name := order[k]? | finish
  -- Still opening, rendering the first pages or verifying: look again later.
  let busy := (s.opening.isSome || s.outlineTask.isSome || s.sigTask.isSome) &&
    s.smokeStep < 600 * scale
  if busy then next 100; return
  let packed := (← run ["winfo", "manager", ".sigbar"]) == "pack"
  let kind := ((Sigs.badge s.sigs).map (kindName ·.kind)).getD "none"
  append s!"{name}: packed {packed} kind {kind} sigs {knownName s.sigs} doc {s.doc.isSome}"
  append s!"{name}-badge: {← run ["set", Sigs.badgeVar]}"
  if name == "stall" then
    let t0 := ((← run ["set", "::safepdf::sgT0"]).toNat?).getD 0
    append s!"stall-elapsed-ms: {(← nowMs) - t0}"
    append s!"stall-timeouts: {(← ses.state.get).timeouts}"
    append s!"stall-max-gap-ms: {← run ["set", "::safepdf::hbMax"]}"
    ses.setStall 0
    ses.setStallOn []
  if packed then
    discard <| run [".sigbar.d", "invoke"]
    discard <| run ["update", "idletasks"]
    append s!"{name}-panel: {← run ["wm", "state", ".sigs"]}"
    let txt ← run [".sigs.t", "get", "1.0", "end-1c"]
    append s!"{name}-text: {" | ".intercalate (txt.splitOn "\n")}"
    discard <| run ["wm", "withdraw", ".sigs"]
  else
    append s!"{name}-panel: none"
  -- The next file.
  let some nextName := order[k + 1]? | finish
  discard <| run ["set", "::safepdf::sgPhase", toString (k + 1)]
  if nextName == "stall" then
    -- Workers that never answer `verifySigs`; a 10 ms heartbeat records the largest gap.
    discard <| Run.Tk.eval "proc ::safepdf::hb {} {
  set n [clock milliseconds]
  set d [expr {$n - $::safepdf::hbLast}]
  if {$d > $::safepdf::hbMax} { set ::safepdf::hbMax $d }
  set ::safepdf::hbLast $n
  after 10 ::safepdf::hb
}"
    discard <| run ["set", "::safepdf::hbMax", "0"]
    discard <| Run.Tk.eval "set ::safepdf::hbLast [clock milliseconds]"
    ses.setStall 600000
    ses.setStallOn ["verifySigs"]
    discard <| run ["set", "::safepdf::sgT0", toString (← nowMs)]
  openPath st ((dir : System.FilePath) / s!"{nextName}.pdf").toString
  if nextName == "stall" then
    let s ← st.get
    let packed := (← run ["winfo", "manager", ".sigbar"]) == "pack"
    append s!"stall-pending: packed {packed} sigs {knownName s.sigs}"
    -- The heartbeat from now on (the smoke open itself waits for the first renders).
    discard <| run ["set", "::safepdf::hbMax", "0"]
    discard <| Run.Tk.eval "set ::safepdf::hbLast [clock milliseconds]"
    discard <| run ["::safepdf::hb"]
  next 100

end SafePdf.Shell.App.Viewer.Smoke
