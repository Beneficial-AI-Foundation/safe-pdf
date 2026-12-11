import SafePdf.Core.Sig.Coverage

/-!
# Signature coverage (task 14.7)

Plan.md §6 Phase 14 ("ByteRange + the coverage theorem"), M14 (2): ByteRange tricks flagged
with the right reason. Fixtures: `Tests/fixtures-sig/` (`generate.py`, stdlib Python,
deterministic; see its docstring for what each file is).

For every fixture, `Sig.Coverage.verifyCoverage` must find exactly one signature field and
return the expected outcome: the coverage (sections in the file's chain, sections covered, the
objects added/changed/freed after signing) for the well-formed files, the flaw tag for the
adversarial ones. For the well-formed files the covered bytes are also checked to be the
covered prefix with exactly the `/Contents` token removed, and the field name is `Sig1`.
-/

namespace SafePdf.Tests.SigCoverage

open SafePdf SafePdf.Core SafePdf.Core.Sig.Coverage

/-- Fixture directory. -/
def dir : System.FilePath := "Tests" / "fixtures-sig"

/-- The expected outcome of a fixture. -/
inductive Expect where
  /-- Coverage: sections, covered sections, changes. -/
  | cover (sections covered : Nat) (changes : List (Nat × ChangeKind))
  /-- A flaw, by tag. -/
  | flaw (tag : String)

/-- The fixtures and their expected outcomes. -/
def cases : List (String × Expect) :=
  [ ("signed.pdf", .cover 1 1 []),
    ("appended.pdf", .cover 2 1 [(3, .changed), (6, .changed), (7, .freed), (8, .added)]),
    ("appended-full.pdf", .cover 2 2 []),
    ("appended-mid.pdf", .flaw "not-revision-end"),
    ("sig-in-update.pdf", .cover 3 2 [(6, .changed)]),
    ("kids.pdf", .cover 1 1 []),
    ("gap-shift.pdf", .flaw "gap-not-contents"),
    ("gap-decoy.pdf", .flaw "gap-not-contents"),
    ("overlap.pdf", .flaw "overlap"),
    ("past-eof.pdf", .flaw "past-eof"),
    ("mid-revision.pdf", .flaw "not-revision-end"),
    ("negative.pdf", .flaw "byterange-negative"),
    ("extra-range.pdf", .flaw "byterange-shape"),
    ("start-nonzero.pdf", .flaw "byterange-start") ]

/-- The trailer changes (as text) and the bytes after the covered prefix of the well-formed
fixtures (tasks 14.19, 14.20): `appended.pdf`'s update drops `/Info`; a prefix followed by
later revisions has their bytes after it. -/
def extras : List (String × List String × Nat) :=
  [ ("signed.pdf", [], 0),
    ("appended.pdf", ["trailer /Info: 7 0 R → absent"], 465),
    ("appended-full.pdf", [], 0),
    ("sig-in-update.pdf", [], 198),
    ("kids.pdf", [], 0) ]

/-- Whether a coverage has the expected trailer changes and trailing bytes (`true` for a
fixture without an `extras` row). -/
def extrasOk (name : String) (c : Coverage) : Bool :=
  match extras.find? (·.1 == name) with
  | some (_, ts, n) => c.trailer.map (·.text) == ts && c.trailing == n
  | none => true

/-- Render an outcome. -/
def showResult : Except Flaw Coverage → String
  | .ok c => s!"cover {c.sections} {c.covered} {reprStr c.changes} range {reprStr c.range} trailer {c.trailer.map (·.text)} trailing {c.trailing}"
  | .error f => s!"flaw {f.tag} ({reprStr f})"

/-- Whether the covered bytes are the prefix `bytes[0, b + c)` minus exactly the hex-string
token `[a, b)`, which starts with `<` and ends with `>`. -/
def coveredOk (bytes : ByteArray) (a b c : Nat) : Bool :=
  let cov := covered bytes a b c
  cov.size + (b - a) == b + c &&
    cov.toList == (bytes.extract 0 a).toList ++ (bytes.extract b (b + c)).toList &&
    bytes[a]? == some 60 && bytes[b - 1]? == some 62

/-- Run one fixture. -/
def runOne (name : String) (ex : Expect) : IO Nat := do
  let bytes ← IO.FS.readBinFile (dir / name)
  match verifyCoverage Limits.default bytes with
  | .error e =>
    IO.println s!"FAIL sig-coverage {name}: file does not open strictly: {reprStr e}"
    return 1
  | .ok [r] =>
    let nameOk := r.field.name.map (·.toList) == some "Sig1".toUTF8.toList
    let ok := match ex, r.result with
      | .cover s k ch, .ok c =>
        c.sections == s && c.covered == k && c.changes == ch && extrasOk name c &&
          coveredOk bytes c.range.1 c.range.2.1 c.range.2.2
      | .flaw t, .error f => f.tag == t
      | _, _ => false
    if ok && nameOk then
      IO.println s!"ok   sig-coverage {name}: {showResult r.result}"
      return 0
    else
      IO.println s!"FAIL sig-coverage {name}: got {showResult r.result} (name ok: {nameOk})"
      return 1
  | .ok rs =>
    IO.println s!"FAIL sig-coverage {name}: expected one signature field, found {rs.length}"
    return 1

/-- **Suite entry point**: the number of failures. -/
def run : IO Nat := do
  let mut fails := 0
  for (name, ex) in cases do
    fails := fails + (← runOne name ex)
  return fails

end SafePdf.Tests.SigCoverage
