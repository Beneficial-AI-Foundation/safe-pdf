import SafePdf.Shell.Fonts.Search
import SafePdf.Shell.Run.Fonts
import SafePdf.Shell.Effect

/-!
# Substitute font programs from the system (tasks 7.7, 9.r7, 17.4c)

Plan.md §6 Phase 7 (pixel faithfulness) and §6 "Phase 17 — Capability theorems". The search
itself is split in two (task 17.4c): the pure candidate lists in `SafePdf.Shell.Fonts.Search`
and the file-system search, the implementation of the `Effect.Op.startupFonts` primitive, in
the interpreter module `SafePdf.Shell.Run.Fonts`. This module re-exports both (so the callers
not yet on the effect layer compile unchanged) and holds the effect-layer entry point
`substFontsApp`: the environment through `Op.getEnv`, the font read through the startup
exception `Op.startupFonts`, the `report` lines through `Op.writeStderr`.
-/

namespace SafePdf.Shell.Fonts

open SafePdf SafePdf.Core SafePdf.Shell.Effect

/-- The directories of a `$SAFEPDF_FONT_DIR` value (`:`-separated, empty parts dropped). -/
def splitDirs : Option String → List String
  | some d => (d.splitOn ":").filter (!·.isEmpty)
  | none => []

#guard splitDirs (some "/a::/b") == ["/a", "/b"] && splitDirs none == []

/-- A face as the interpreter returns it (`Effect.FontFace`) as a `Found`. -/
def Found.ofFace (f : FontFace) : Found :=
  { face := f.face, path := f.path, bytes := f.bytes, index := f.index }

/-- **The substitute table, on the effect layer** (`loadSubstFonts` as an `App` program):
reads `SAFEPDF_SUBST_FONTS`, `HOME` and `SAFEPDF_FONT_DIR`, then the fonts through
`Op.startupFonts` (allowed only during startup), and with `SAFEPDF_SUBST_FONTS=report` prints
the choice on stderr. -/
def substFontsApp (limits : Limits) : App Raster.Subst.SubstFonts := do
  let mode ← App.perform (.getEnv .substFonts)
  let home ← App.perform (.getEnv .home)
  let dirs ← App.perform (.getEnv .fontDir)
  let faces ← App.perform (.startupFonts
    { home := home.filter (!·.isEmpty), userDirs := splitDirs dirs, noSubst := mode == some "0" })
  let fs := faces.map Found.ofFace
  if mode == some "report" then
    for l in reportLines limits fs do
      App.perform (.writeStderr (l.push '\n').toUTF8 false)
  return tableOf limits fs

end SafePdf.Shell.Fonts
