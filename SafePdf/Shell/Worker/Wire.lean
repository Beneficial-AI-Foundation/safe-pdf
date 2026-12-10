import SafePdf.Shell.Fonts
import SafePdf.Shell.Effect
import SafePdf.Shell.Worker.Protocol
import SafePdf.Shell.Worker.Stream

/-!
# Document worker: frame I/O shared by the worker and the client (task 12.2a)

Plan.md §6 Phase 12 ("Restricted, stoppable document worker"); since task 17.2 also
Plan.md §6 "Phase 17 — Capability theorems". Reading and writing the frames of
`SafePdf.Shell.Worker.Protocol`: the worker's side as `App` programs over `Op.readStdin` /
`Op.writeStdout` (`stdinFrame`, `stdoutWrite`; no raw `IO`), the viewer's side on a raw stream
in `SafePdf.Shell.Worker.Stream` (until task 17.4b ports the client). Reading
is exactly `Protocol.decodeFrame` split into its two steps — the 4-byte header
(`Protocol.readHeader`, checked against the cap **before** any payload byte is read, so an
over-long header costs nothing) and then the payload (`Protocol.decodeBody`).

`workerFonts` is the substitute-font table the worker renders with. It searches the fixed
system font directories plus what the startup configuration names (task 12.2d: flags
`--home=DIR` for `DIR/Library/Fonts`, `--font-dir=DIR`, `--no-subst`; the viewer passes its
`$HOME`, `$SAFEPDF_FONT_DIR` and `$SAFEPDF_SUBST_FONTS=0` this way), so it does not depend on
the environment, which the client clears (`inheritEnv := false`). The worker reads these files
once at startup, before it confines itself (task 12.2b), through `Op.startupFonts` (task 17.2;
the interpreter runs the same search). `workerFaces`/`workerFonts` here are the raw-`IO`
search for tests, which render in-process with the same table to compare pixels; the shipped
worker does not reach them.
-/

namespace SafePdf.Shell.Worker

open SafePdf SafePdf.Core SafePdf.Shell.Effect

/-- What arrives on a stream. -/
inductive Incoming where
  /-- End of input before a frame started. -/
  | eof
  /-- A complete frame's payload. -/
  | frame (payload : ByteArray)
  /-- A header announcing `len` bytes, above the cap (the payload was not read). -/
  | tooLong (len : Nat)
  /-- End of input inside a frame (`got` bytes of the frame received). -/
  | truncated (got : Nat)

/-- The loop of `stdinExact`: `fuel` reads at most, each appending a non-empty chunk of at most
1 MiB to `buf` until it holds `n` bytes; an empty read (end of input) stops it. -/
def stdinExactGo (n : Nat) : Nat → ByteArray → App ByteArray
  | 0, buf => pure buf
  | fuel + 1, buf =>
    if buf.size < n then
      App.bind (App.op (.readStdin (min (n - buf.size) (1 <<< 20)))) fun chunk =>
        if chunk.isEmpty then pure buf else stdinExactGo n fuel (buf ++ chunk)
    else pure buf

/-- **Read exactly `n` bytes from stdin** (task 17.2: an `App` program over `Op.readStdin`), in
chunks of at most 1 MiB; fewer only at end of input. The buffer grows with the data actually
received (no up-front allocation of `n` bytes). Every chunk is non-empty, so `n` reads
suffice (the fuel). -/
def stdinExact (n : Nat) : App ByteArray :=
  stdinExactGo n n (ByteArray.emptyWithCapacity (min n (1 <<< 20)))

/-- Read one frame from stdin with payload cap `cap` (the header first, checked against the
cap before any payload byte is read). -/
def stdinFrame (cap : Nat) : App Incoming :=
  App.bind (stdinExact 4) fun hdr =>
    if hdr.size == 0 then pure .eof
    else match Protocol.readHeader hdr 0 with
      | none => pure (.truncated hdr.size)
      | some len =>
        if cap < len then pure (.tooLong len)
        else App.bind (stdinExact len) fun body =>
          if body.size < len then pure (.truncated (4 + body.size)) else pure (.frame body)

/-- Write bytes to stdout and flush. -/
def stdoutWrite (b : ByteArray) : App Unit := App.op (.writeStdout b true)

/-- Write one line to stderr and flush. -/
def stderrLine (s : String) : App Unit := App.op (.writeStderr (s ++ "\n").toUTF8 true)

/-- The substitute faces the worker uses (file, bytes, face index): none with `noSubst`,
else those found in the fixed system font directories and in the directories the startup
configuration names (`home`'s `Library/Fonts`, `fontDirs`) — the viewer's own search
(`Fonts.systemConfig`) when the viewer passes its environment as flags (task 12.2d). Every
file is read here, in full. The worker runs the same search once, **before** it confines
itself, through `Op.startupFonts` (task 17.2, `SafePdf.Shell.Worker.Startup.startup`; the
interpreter's case is this function's body), and opens no file afterwards; this raw-`IO`
copy is for the tests, which compare pixels with the worker's. -/
def workerFaces (c : Protocol.StartConfig := {}) : IO (List Fonts.Found) := do
  if c.noSubst then return []
  let cfg ← Fonts.listVersions
    { home := c.home.map System.FilePath.mk, userDirs := c.fontDirs }
  Fonts.findFacesIn cfg

/-- **The worker's substitute fonts**: the table of `workerFaces c` (parsed lazily, purely,
under `limits`). Tests render in-process with the same table. -/
def workerFonts (limits : Limits) (c : Protocol.StartConfig := {}) :
    IO Raster.Subst.SubstFonts := do
  return Fonts.tableOf limits (← workerFaces c)

/-- `Core.Doc.Rotation` as quarter turns. -/
def rotationToNat : Doc.Rotation → Nat
  | .r0 => 0
  | .r90 => 1
  | .r180 => 2
  | .r270 => 3

/-- Quarter turns as a `Core.Doc.Rotation` (`none` above 3). -/
def rotationOfNat? : Nat → Option Doc.Rotation
  | 0 => some .r0
  | 1 => some .r90
  | 2 => some .r180
  | 3 => some .r270
  | _ => none

end SafePdf.Shell.Worker
