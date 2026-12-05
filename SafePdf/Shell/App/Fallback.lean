import SafePdf.Shell.Worker.Serve

/-!
# The viewer's in-process fallback: the switch and the in-process open (task 13.14a)

Plan.md §6 Phase 13 (Hardening II), ledger Decision 13.12 ("Document work leaves the GUI
processes"): the confined document worker (`SafePdf.Shell.Worker`) does all document work;
**release builds have no in-process fallback** — a missing worker executable or a worker that
cannot confine itself makes the Tk viewer refuse the open with a message, as the macOS app does.
The decision is pending the human's confirmation, so the policy is this one module:

* `inReleaseBuilds` — **the switch** (`false`). Flipping it to `true` gives release builds the
  in-process fallback back (the status line still always says so).
* `devBuild` — set to `true` only by the development/test executable `viewer-dev`
  (`apps/SafePdfViewerDev.lean`, `lake build viewer-dev`) before anything else runs. The release
  executable `viewer` never sets it, and no environment variable or argument does, so a release
  binary cannot be switched to in-process work at run time.
* `allowed` — whether this process may render, extract and parse in-process when the worker is
  off (`SAFEPDF_VIEWER_WORKER=0`, honoured only then) or missing.
* `openLocal` — the in-process open of the fallback: `SafePdf.Api.openBytes` and the document
  facts by **the worker's own function** (`Serve.factsOf`), so both paths fill the window from the
  same `DocFacts`. Everything else the fallback does in-process (renders, the text index, links,
  the outline) stays where it was in `Viewer`, reached only while `State.local` holds this parse.

This is the only GUI module that imports `Serve` (13.16's reach guard: the module to exempt or
leave out of release builds).
-/

namespace SafePdf.Shell.App.Fallback

open SafePdf

/-- **The switch** (ledger Decision 13.12, pending the human's confirmation): whether release
builds keep the in-process fallback. `false`: only the development build `viewer-dev` has it. -/
def inReleaseBuilds : Bool := false

/-- Whether this executable is the development/test build `viewer-dev`: set by its root
(`apps/SafePdfViewerDev.lean`) before `main` runs, never by the release `viewer`. -/
initialize devBuild : IO.Ref Bool ← IO.mkRef false

/-- Whether this process may do document work in-process when the worker is off or missing:
the development build, or every build once `inReleaseBuilds` is flipped. -/
def allowed : IO Bool := return inReleaseBuilds || (← devBuild.get)

/-- **The fallback's in-process open** of `bytes` under `limits` (the lenient path allowed, as
the worker's `openDoc` from the viewer): the parsed document and its facts, computed by the
worker's own `Serve.factsOf`; an error text otherwise. -/
def openLocal (limits : Limits) (bytes : ByteArray) :
    Except String (Core.Doc.Doc × Worker.Protocol.DocFacts) :=
  match Api.openBytes bytes { limits } with
  | .ok d => .ok (d.doc, Worker.Serve.factsOf limits d.doc)
  | .error e => .error e.message

end SafePdf.Shell.App.Fallback
