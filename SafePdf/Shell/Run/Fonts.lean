import SafePdf.Shell.Fonts.Search
import SafePdf.Shell.Run.Read

/-!
# Substitute fonts: the file-system search (tasks 7.7, 9.r7, 17.4c)

Plan.md §6 Phase 7 and §6 "Phase 17 — Capability theorems". The search order and candidate
files are the pure `SafePdf.Shell.Fonts.Search`; this module lists the version directories and
reads the candidates. It is the implementation of the `Effect.Op.startupFonts` primitive
(`Run.runPrim`), so it is an interpreter module (`SafePdf.Shell.Run.*`, where the capability
scan allows file IO). The declarations keep their names (`SafePdf.Shell.Fonts.*`) and
`SafePdf.Shell.Fonts` re-exports them, so the callers not yet on the effect layer (the viewer
until 17.4b, the worker's `Wire.workerFaces` until 17.2, the macOS FFI, tests) compile
unchanged. `findFaces`, `findFiles`, `systemConfig`, `userDirs` and `loadSubstFonts` read the
environment directly; ported code uses `Fonts.substFontsApp` (`Op.getEnv`,
`Op.startupFonts`).
-/

namespace SafePdf.Shell.Fonts

open SafePdf SafePdf.Core
open SafePdf.Core.Font (Std14)

/-- The sub-directory names of `dir` (none when unreadable), newest version first, at most
`maxListed`. -/
def listVersionDirs (dir : System.FilePath) : IO (List String) := do
  try
    let es ← dir.readDir
    let mut out := []
    for e in es do
      if (← e.path.isDir) then out := e.fileName :: out
    return (sortVersions out).take maxListed
  catch _ => return []

/-- Fill `c.versions`: list the Ghostscript and TeX Live directories below the root. -/
def listVersions (c : SearchConfig) : IO SearchConfig := do
  let mut vs := []
  for d in ghostscriptDirs ++ texliveDirs do
    vs := vs ++ [(d, ← listVersionDirs (c.at d))]
  return { c with versions := vs }

/-- The bytes of a regular file of at most `maxFontFileBytes`, if readable. -/
def readFont (p : System.FilePath) : IO (Option ByteArray) := do
  try
    let md ← p.metadata
    if md.type != .file then return none
    -- The shared capped read (task 12.1): a font file that grows past the cap is absent.
    match ← Read.readFile p maxFontFileBytes .inputBytes with
    | .ok b => return some b
    | .error _ => return none
  catch _ => return none

/-- A file read once per search (macOS's three collections serve four faces each). -/
abbrev FileCache := List (System.FilePath × Option ByteArray)

/-- Read through the cache. -/
def readCached (cache : FileCache) (p : System.FilePath) : IO (Option ByteArray × FileCache) := do
  match cache.lookup p with
  | some b => return (b, cache)
  | none =>
    let b ← readFont p
    return (b, (p, b) :: cache)

/-- The first candidate that is readable and, for `.psName`, has a face of that name. -/
def firstFace (f : Std14) : List Candidate → FileCache → IO (Option Found × FileCache)
  | [], cache => return (none, cache)
  | k :: rest, cache => do
    let (b, cache) ← readCached cache k.path
    match b with
    | none => firstFace f rest cache
    | some b =>
      match k.pick with
      | .first => return (some ⟨f, k.path, b, 0⟩, cache)
      | .psName n =>
        match Font.TrueType.faceByPsName? b n with
        | some i => return (some ⟨f, k.path, b, i⟩, cache)
        | none => firstFace f rest cache

/-- **Find the substitute faces** for configuration `c` (`c.versions` filled by
`listVersions`): each face with the file and face index found for it. -/
def findFacesIn (c : SearchConfig) : IO (List Found) := do
  let mut cache : FileCache := []
  let mut out := []
  for f in allFaces do
    let (r, cache') ← firstFace f (candidates c f) cache
    cache := cache'
    if let some x := r then out := out ++ [x]
  return out

/-- The directories of `$SAFEPDF_FONT_DIR`. -/
def userDirs : IO (List String) := do
  match ← IO.getEnv "SAFEPDF_FONT_DIR" with
  | some d => return (d.splitOn ":").filter (!·.isEmpty)
  | none => return []

/-- The configuration in use: root `/`, `$HOME`, `$SAFEPDF_FONT_DIR`, listed versions. -/
def systemConfig : IO SearchConfig := do
  let home := (← IO.getEnv "HOME").filter (!·.isEmpty) |>.map System.FilePath.mk
  listVersions { home, userDirs := ← userDirs }

/-- **Find the substitute faces on this system**. Empty when `SAFEPDF_SUBST_FONTS=0`. -/
def findFaces : IO (List Found) := do
  if (← IO.getEnv "SAFEPDF_SUBST_FONTS") == some "0" then return []
  findFacesIn (← systemConfig)

/-- **Find the substitute font files**: each face with its file and contents (face indices
dropped; `findFaces` keeps them). Empty when `SAFEPDF_SUBST_FONTS=0`. -/
def findFiles : IO (List (Std14 × System.FilePath × ByteArray)) := do
  return (← findFaces).map fun x => (x.face, x.path, x.bytes)

/-- **The substitute table** for the core renderer (`Core.Raster.Glyph.renderDocPage …
(subst := …)`): the faces found, parsed lazily under `limits`. With
`SAFEPDF_SUBST_FONTS=report` the choice is printed on stderr first. -/
def loadSubstFonts (limits : Limits) : IO Raster.Subst.SubstFonts := do
  let fs ← findFaces
  if (← IO.getEnv "SAFEPDF_SUBST_FONTS") == some "report" then
    for l in reportLines limits fs do IO.eprintln l
  return tableOf limits fs

end SafePdf.Shell.Fonts
