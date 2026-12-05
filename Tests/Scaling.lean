import SafePdf
import SafePdf.Core.Write.Annots
import SafePdf.Shell.App.Xfdf
import SafePdf.Shell.App.Save
import SafePdf.Shell.App.BibLean.Annots
import SafePdf.Shell.App.Select
import SafePdf.Shell.Worker.Protocol
import SafePdf.Shell.Views.Objects

/-!
# Scaling suite (task 13.3; Plan.md §6 Phase 13, §7)

Every probe builds an input in memory at `n` and at `2n`, times one public entry point
(`Api.openBytes`, `Api.pageText`, `Api.pageLinks`, `Api.outline`, `Api.renderPage`,
`Core.Write.Annots.writeMarks` = `Incremental.writeAnnots`, the XFDF reader and writer, the
search over a page index, the worker protocol decoder) and fails when `t(2n) > 3 × t(n)`.
A linear entry point gives about 2×, a quadratic one 4×, so 3× separates them.
Input construction is not timed. Each probe's result is also checked (`ok`: the entry point
accepted the input and gave the expected shape), so a probe that quietly hits a `Limits`
bound and returns `limitExceeded` at both sizes fails instead of passing on a flat time.

## Noise handling (machine load varies, other builds run in parallel)

* **Minimum of three.** A timing is the minimum of three runs of the entry point (the
  minimum, not the mean: load only ever adds time).
* **Calibration.** The probe starts at its `n0` and doubles `n` (up to `maxN`) until one run
  takes at least `floorMs` = 30 ms, so a fast machine measures larger inputs and the
  timer's resolution and scheduler jitter stay small against `t(n)`. Calibration runs are
  discarded.
* **Second round.** When the ratio exceeds 3, both sizes are measured again (three more
  runs each) and the minimum over all six runs is used. Only a probe that fails twice fails.
* **Floor.** If `t(n)` is still under 30 ms at `maxN` (the input is capped by a `Limits`
  bound), the comparison uses `max t(n) 30 ms`; the row is marked `(below floor)`.
* **Known probes.** `known := "13.x"` turns a failure into a printed `WARN` naming the
  ledger row; a known probe that passes prints a `NOTE` to remove the tag. A known probe
  never counts as a failure. M13 needs no tagged probe.

The table has one row per probe: entry point, `n`, `t(n)`, `t(2n)`, the ratio and the status.
Excluded from `scripts/compiled-vs-interpreted.sh` (wall-clock figures, like `adversarial`).
-/

namespace SafePdf.Tests.Scaling

open SafePdf SafePdf.Core

/-! ## Timing harness -/

/-- Smallest `t(n)` (milliseconds) a measurement should have. -/
def floorMs : Nat := 30

/-- `t(2n) > ratioMax × t(n)` fails (quadratic gives 4). -/
def ratioMax : Nat := 3

/-- One probe. -/
structure Probe where
  /-- Name of the probe. -/
  name : String
  /-- The public entry point under test. -/
  entry : String
  /-- Starting `n` of the calibration. -/
  n0 : Nat
  /-- Largest `n` the calibration reaches (a bound of `Limits` or the generator). -/
  maxN : Nat
  /-- Builds the input for `n` (untimed) and returns the timed action: whether the entry
  point accepted the input as expected, and a checksum of its result. -/
  setup : Nat → IO (IO (Bool × Nat))
  /-- Ledger row of a known super-linear probe. -/
  known : Option String := none

/-- Hides `input` from the compiler until the timed action runs, so the work cannot be
floated out of the timed region. -/
def prep {α : Type} (input : α) (run : α → Bool × Nat) : IO (IO (Bool × Nat)) := do
  let r ← IO.mkRef input
  return do
    let x ← r.get
    pure (run x)

/-- Nanoseconds of one run; the result is demanded before the clock is read again. -/
def timeOnce (act : IO (Bool × Nat)) : IO (Nat × Bool) := do
  let t0 ← IO.monoNanosNow
  let (ok, v) ← act
  if v == 0xFFFFFFFFFFFFFFF then IO.println "?"
  let t1 ← IO.monoNanosNow
  return (t1 - t0, ok)

/-- Minimum of `k` runs, and whether every run was `ok`. -/
def minOf (act : IO (Bool × Nat)) (k : Nat) : IO (Nat × Bool) := do
  let mut best := 0
  let mut all := true
  for i in [0:k] do
    let (t, ok) ← timeOnce act
    best := if i == 0 then t else min best t
    all := all && ok
  return (best, all)

/-- Milliseconds with one decimal. -/
def ms (ns : Nat) : String :=
  let t := ns / 100000
  s!"{t / 10}.{t % 10}"

/-- A ratio with two decimals. -/
def ratioS (a b : Nat) : String :=
  let r := a * 100 / max b 1
  s!"{r / 100}.{if r % 100 < 10 then "0" else ""}{r % 100}"

/-- One measured probe. -/
structure Row where
  /-- The size. -/
  n : Nat
  /-- `t(n)` in ns. -/
  t1 : Nat
  /-- `t(2n)` in ns. -/
  t2 : Nat
  /-- Both inputs accepted. -/
  ok : Bool

/-- Verdict of a pair of timings. -/
def pass (t1 t2 : Nat) : Bool := t2 ≤ ratioMax * max t1 (floorMs * 1000000)

/-- Calibrates `n`, measures `n` and `2n`, repeats once when the ratio fails. -/
def measure (p : Probe) : IO Row := do
  let mut n := p.n0
  let mut act ← p.setup n
  repeat
    let (t, _) ← minOf act 1
    if t ≥ floorMs * 1250000 || n * 2 > p.maxN then break
    n := n * 2
    act ← p.setup n
  let act2 ← p.setup (2 * n)
  let (a, oka) ← minOf act 3
  let (b, okb) ← minOf act2 3
  if pass a b then return ⟨n, a, b, oka && okb⟩
  let (a', oka') ← minOf act 3
  let (b', okb') ← minOf act2 3
  return ⟨n, min a a', min b b', oka && okb && oka' && okb'⟩

/-- Runs one probe, prints its row; 1 on failure. -/
def runProbe (p : Probe) : IO Nat := do
  let r ← measure p
  let below := r.t1 < floorMs * 1000000
  let okT := pass r.t1 r.t2
  let status :=
    if !r.ok then "FAIL (entry point refused the input or returned an unexpected shape)"
    else if okT then (if below then "ok (below floor)" else "ok")
    else match p.known with
      | some k => s!"WARN known {k}: super-linear"
      | none => "FAIL super-linear"
  let note := match p.known with
    | some k => if r.ok && okT then s!"  NOTE: known {k} probe is within {ratioMax}x at this n (check `n` and 2n series before removing the tag)" else ""
    | none => ""
  IO.println s!"  {p.name} [{p.entry}] n={r.n} t(n)={ms r.t1} ms t(2n)={ms r.t2} ms ratio={ratioS r.t2 r.t1} {status}{note}"
  (← IO.getStdout).flush
  if !r.ok then return 1
  if okT then return 0
  return if p.known.isSome then 0 else 1

/-! ## Building inputs -/

/-- `f 0 ++ f 1 ++ … ++ f (n-1)`. -/
def gen (n : Nat) (f : Nat → String) : String := Id.run do
  let mut s := ""
  for i in [0:n] do
    s := s ++ f i
  return s

/-- Zero-padded decimal. -/
def pad (w n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

/-- `N 0 obj … endobj` for object `k`. -/
def objBytes (k : Nat) (body : ByteArray) : ByteArray :=
  s!"{k} 0 obj\n".toUTF8 ++ body ++ "\nendobj\n".toUTF8

/-- A stream object body. -/
def streamBody (dictExtra : String) (data : ByteArray) : ByteArray :=
  s!"<< {dictExtra} /Length {data.size} >>\nstream\n".toUTF8 ++ data ++ "\nendstream".toUTF8

/-- A PDF whose objects `1 …` are `bodies`, with a classic xref table; also the offset of
the `xref` keyword. Root is object 1. -/
def mkPdfX (bodies : Array ByteArray) : ByteArray × Nat := Id.run do
  let mut out := "%PDF-1.7\n".toUTF8
  let mut offs : Array Nat := #[]
  for b in bodies do
    offs := offs.push out.size
    out := out ++ objBytes offs.size b
  let xr := out.size
  let mut x := s!"xref\n0 {bodies.size + 1}\n0000000000 65535 f \n"
  for o in offs do
    x := x ++ s!"{pad 10 o} 00000 n \n"
  x := x ++ s!"trailer\n<< /Size {bodies.size + 1} /Root 1 0 R >>\nstartxref\n{xr}\n%%EOF\n"
  return (out ++ x.toUTF8, xr)

/-- `mkPdfX` without the offset. -/
def mkPdf (bodies : Array ByteArray) : ByteArray := (mkPdfX bodies).1

/-- Big-endian bytes of `v` in `w` bytes. -/
def be (w v : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:w] do
    b := b.push (UInt8.ofNat ((v >>> (8 * (w - 1 - i))) % 256))
  return b

/-- A PDF with an xref **stream**: `plain` objects `1 …`, then (when `packed` is not empty)
an object stream holding the `packed` bodies, then the xref stream. Root is object 1. -/
def mkPdfXS (plain packed : Array ByteArray) : ByteArray := Id.run do
  let p := plain.size
  let c := packed.size
  let osNum := p + 1
  let firstPacked := p + 2
  let xrNum := if c == 0 then p + 1 else p + c + 2
  let mut offs : Array Nat := #[]
  let mut out := "%PDF-1.7\n".toUTF8
  for b in plain do
    offs := offs.push out.size
    out := out ++ objBytes offs.size b
  let mut ent := be 1 0 ++ be 4 0 ++ be 4 65535
  for o in offs do
    ent := ent ++ be 1 1 ++ be 4 o ++ be 4 0
  if c > 0 then
    let mut hdr := ""
    let mut body := ByteArray.empty
    for i in [0:c] do
      hdr := hdr ++ s!"{firstPacked + i} {body.size} "
      body := body ++ packed[i]?.getD ByteArray.empty ++ " ".toUTF8
    let h := hdr.toUTF8
    ent := ent ++ be 1 1 ++ be 4 out.size ++ be 4 0
    out := out ++ objBytes osNum (streamBody s!"/Type /ObjStm /N {c} /First {h.size}" (h ++ body))
    for i in [0:c] do
      ent := ent ++ be 1 2 ++ be 4 osNum ++ be 4 i
  ent := ent ++ be 1 1 ++ be 4 out.size ++ be 4 0
  let xr := out.size
  out := out ++ objBytes xrNum
    (streamBody s!"/Type /XRef /Size {xrNum + 1} /W [1 4 4] /Root 1 0 R" ent)
  return out ++ s!"startxref\n{xr}\n%%EOF\n".toUTF8

/-- Box of a page wide enough for `n` glyphs in one line. -/
def wideBox : String := "[0 0 100000000 100]"

/-- Box of a page for painting probes. -/
def smallBox : String := "[0 0 200 200]"

/-- The standard one-page document: Helvetica is object 5, `extra` objects follow from 6. -/
def page1 (box content : String) (resources : String := "/Font << /F1 5 0 R >>")
    (catalogExtra : String := "") (pageExtra : String := "") (extra : Array ByteArray := #[]) :
    ByteArray :=
  mkPdf (#[
    s!"<< /Type /Catalog /Pages 2 0 R {catalogExtra} >>".toUTF8,
    "<< /Type /Pages /Kids [3 0 R] /Count 1 >>".toUTF8,
    s!"<< /Type /Page /Parent 2 0 R /MediaBox {box} /Contents 4 0 R /Resources << {resources} >> {pageExtra} >>".toUTF8,
    streamBody "" content.toUTF8,
    "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>".toUTF8] ++ extra)

/-! ## Probe constructors -/

/-- Opens the bytes with `lim` and reads the page count. -/
def openP (name : String) (n0 maxN : Nat) (mk : Nat → ByteArray) (pages : Nat → Nat := fun _ => 1)
    (lim : Limits := {}) (repaired : Bool := false) (known : Option String := none) : Probe where
  name := name
  entry := "Api.openBytes"
  n0 := n0
  maxN := maxN
  known := known
  setup n := prep (mk n) fun bytes =>
    match Api.openBytes bytes { limits := lim } with
    | .ok d => (d.pageCount == pages n && d.repaired == repaired, d.pageCount + 1)
    | .error _ => (false, 0)

/-- Opens the document once (untimed) and times `act` on it. -/
def onDoc (name entry : String) (n0 maxN : Nat) (mk : Nat → ByteArray)
    (act : Nat → Api.Document → Bool × Nat) (lim : Limits := {}) (known : Option String := none) :
    Probe where
  name := name
  entry := entry
  n0 := n0
  maxN := maxN
  known := known
  setup n := match Api.openBytes (mk n) { limits := lim } with
    | .ok d => prep d (act n)
    | .error _ => pure (pure (false, 0))

/-- Page text: `expect n` glyphs. -/
def textP (name : String) (n0 maxN : Nat) (mk : Nat → ByteArray) (expect : Nat → Nat := id)
    (known : Option String := none) : Probe :=
  onDoc name "Api.pageText" n0 maxN mk (known := known) fun n d =>
    match Api.pageText d 0 with
    | .ok t => (t.glyphs.size == expect n, t.glyphs.size + t.lines.size + 1)
    | .error _ => (false, 0)

/-- Rendering at zoom 1. -/
def renderP (name : String) (n0 maxN : Nat) (mk : Nat → ByteArray) (known : Option String := none)
    -- Render probes measure the renderer's scaling, not the render work allowance (13.4b; that
    -- has its own tests and adversarial files), so the allowance is raised by default: as the
    -- renderer got faster (13.19) the calibration grew `rect-fills` past the default allowance
    -- and `Api.renderPage` correctly answered `limitExceeded .renderWork`.
    (lim : Limits := { renderStepFactor := 1000000 }) : Probe :=
  onDoc name "Api.renderPage" n0 maxN mk (known := known) (lim := lim) fun _ d =>
    match Api.renderPage d 0 1 with
    | .ok img => (img.data.size == 4 * img.w * img.h, img.data.size + 1)
    | .error _ => (false, 0)

/-- Content of a text page: `BT /F1 10 Tf 0 50 Td …body… ET`. -/
def textPage (body : String) (resources : String := "/Font << /F1 5 0 R >>")
    (extra : Array ByteArray := #[]) : ByteArray :=
  page1 wideBox s!"BT /F1 10 Tf 0 50 Td {body} ET" resources (extra := extra)

/-- Content of a painting page. -/
def paintPage (body : String) (resources : String := "") (extra : Array ByteArray := #[]) :
    ByteArray :=
  page1 smallBox body resources (extra := extra)

/-- Grid position of item `i` inside the 200 × 200 page. -/
def gx (i : Nat) : Nat := (i * 7) % 190
/-- Grid position of item `i` inside the 200 × 200 page. -/
def gy (i : Nat) : Nat := (i * 13 / 7) % 190

/-! ## Probes that were linear when measured (2026-11-25) and the wave-1 fixes -/

/-- A catalog with `n` keys and a page tree of `n` kids. -/
def kidsDoc (n : Nat) : ByteArray :=
  mkPdf (#[
    "<< /Type /Catalog /Pages 2 0 R >>".toUTF8,
    s!"<< /Type /Pages /Kids [{gen n fun i => s!"{i + 3} 0 R "}] /Count {n} >>".toUTF8] ++
    (Array.range n).map fun _ =>
      "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] >>".toUTF8)

/-- The base document plus `n` incremental revisions rewriting the font object. -/
def revisionsDoc (n : Nat) : ByteArray := Id.run do
  let (base, xr) := mkPdfX #[
    "<< /Type /Catalog /Pages 2 0 R >>".toUTF8,
    "<< /Type /Pages /Kids [3 0 R] /Count 1 >>".toUTF8,
    "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] >>".toUTF8]
  let mut out := base
  let mut prev := xr
  for i in [0:n] do
    let off := out.size
    out := out ++ objBytes 3 s!"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] /R {i} >>".toUTF8
    let xo := out.size
    out := out ++ s!"xref\n3 1\n{pad 10 off} 00000 n \ntrailer\n<< /Size 4 /Root 1 0 R /Prev {prev} >>\nstartxref\n{xo}\n%%EOF\n".toUTF8
    prev := xo
  return out

/-- The base document plus `n` incremental revisions each adding a new object: revision `i`
adds object `4 + i` with `/Size 5 + i` (task 13.30). Every section lists a new object number,
so a merge that folds each revision into the growing merged list costs `O(n²)` (the case that
exposed the right fold of `mergeTwo` in `mergeChain`, 13.23); `revisionsDoc` rewrites one
object, so its merged list stays at four entries. -/
def revisionsNewDoc (n : Nat) : ByteArray := Id.run do
  let (base, xr) := mkPdfX #[
    "<< /Type /Catalog /Pages 2 0 R >>".toUTF8,
    "<< /Type /Pages /Kids [3 0 R] /Count 1 >>".toUTF8,
    "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] >>".toUTF8]
  let mut out := base
  let mut prev := xr
  for i in [0:n] do
    let off := out.size
    out := out ++ objBytes (4 + i) s!"<< /R {i} >>".toUTF8
    let xo := out.size
    out := out ++ s!"xref\n{4 + i} 1\n{pad 10 off} 00000 n \ntrailer\n<< /Size {5 + i} /Root 1 0 R /Prev {prev} >>\nstartxref\n{xo}\n%%EOF\n".toUTF8
    prev := xo
  return out

/-- The probes measured linear before 13.3 and the two wave-1 fixes (13.1, 13.2). -/
def baseline : List Probe := [
  openP "objects" 2000 1000000 (fun n =>
    page1 smallBox "" (extra := (Array.range n).map fun i => s!"<< /N {i} >>".toUTF8)),
  openP "page-tree-kids" 500 100000 kidsDoc (pages := id),
  textP "tj-ops" 1000 1000000 (fun n => textPage (gen n fun _ => "(a) Tj ")),
  textP "tj-array" 1000 1000000 (fun n => textPage s!"[{gen n fun _ => "(a) -1 "}] TJ"),
  textP "long-string" 1000 4000000 (fun n => textPage s!"({String.ofList (List.replicate n 'a')}) Tj"),
  textP "bdc-emc" 1000 1000000 (fun n => textPage (gen n fun _ => "/Span <</MCID 0>> BDC (a) Tj EMC ")),
  openP "revisions" 100 100000 revisionsDoc (lim := { maxRevisions := 1000000 }),
  openP "revisions-new-objects" 100 100000 revisionsNewDoc (lim := { maxRevisions := 1000000 }),
  onDoc "link-annots" "Api.pageLinks" 256 2048
    (fun n => page1 smallBox "" (pageExtra := s!"/Annots [{gen n fun i => s!"{i + 6} 0 R "}]")
      (extra := (Array.range n).map fun _ =>
        "<< /Type /Annot /Subtype /Link /Rect [0 0 10 10] /Dest [3 0 R /Fit] >>".toUTF8))
    (fun n d => match Api.pageLinks d 0 with
      | .ok ls => (ls.length == n, ls.length + 1)
      | .error _ => (false, 0)),
  renderP "small-paths" 500 1000000 (fun n =>
    paintPage (gen n fun i => s!"{gx i} {gy i} m {gx i + 3} {gy i} l {gx i} {gy i + 3} l f ")),
  renderP "rect-fills" 500 1000000 (fun n =>
    paintPage (gen n fun i => s!"{gx i} {gy i} 5 5 re f ")),
  renderP "strokes" 500 1000000 (fun n =>
    paintPage (gen n fun i => s!"{gx i} {gy i} m {gx i + 5} {gy i + 5} l S ")),
  renderP "bezier-strokes" 500 1000000 (fun n =>
    paintPage (gen n fun i => s!"{gx i} {gy i} m {gx i + 2} {gy i + 5} {gx i + 5} {gy i + 5} {gx i + 6} {gy i} c S ")),
  -- 13.4b: these two probes exceed the render work allowance at the larger sizes (that is what
  -- the allowance is for: `Api.renderPage` then answers `limitExceeded .renderWork` in bounded
  -- time); the allowance is raised here so that the probes still measure the scaling of the
  -- renderer itself.
  renderP "clipped-fills" 500 1000000 (fun n =>
    paintPage (gen n fun i => s!"q {gx i} {gy i} 10 10 re W n 0 0 200 200 re f Q "))
    (lim := { renderStepFactor := 1000000 }),
  renderP "stacked-clips" 200 1000000 (fun n =>
    paintPage (s!"q " ++ gen n (fun i => s!"{i % 50} 0 200 200 re W n ") ++ "0 0 200 200 re f Q"))
    (lim := { renderStepFactor := 1000000 }),
  -- 13.1: one path of n segments (quadratic before wave 1)
  renderP "one-path-segments" 500 60000 (fun n =>
    paintPage (s!"0 0 m " ++ gen n (fun i => s!"{gx i} {gy i} l ") ++ "S")),
  -- 13.2: a dictionary of n keys (quadratic before wave 1)
  openP "dict-keys" 1000 1000000 (fun n =>
    page1 smallBox "" (catalogExtra := gen n fun i => s!"/K{i} {i} ")),
  textP "inline-dict-keys" 1000 1000000 (fun n =>
    page1 wideBox s!"BT /F1 10 Tf 0 50 Td (a) Tj ET q BI /W 1 /H 1 /BPC 8 /CS /G {gen n fun i => s!"/K{i} {i} "} ID \x00 EI Q")
    (expect := fun _ => 1) ]

/-! ## Probes added by 13.3 (`not yet probed`) -/

/-- Resources of `n` entries in category `cat`, entry `i` being `entry i`. -/
def resDict (cat : String) (n : Nat) (entry : Nat → String) : String :=
  s!"/{cat} << {gen n fun i => s!"/R{i} {entry i} "}>>"

/-- `n` distinct objects `Helvetica`, numbered from 6. -/
def fontObjs (n : Nat) : Array ByteArray :=
  (Array.range n).map fun _ => "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>".toUTF8

/-- Unused objects `<< /N i >>`. -/
def unusedBodies (n : Nat) : Array ByteArray :=
  (Array.range n).map fun i => s!"<< /N {i} >>".toUTF8

/-- The three objects every one-page xref-stream document starts with. -/
def head3 (pageExtra : String := "") : Array ByteArray := #[
  "<< /Type /Catalog /Pages 2 0 R >>".toUTF8,
  "<< /Type /Pages /Kids [3 0 R] /Count 1 >>".toUTF8,
  s!"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] {pageExtra} >>".toUTF8]

/-- `n` unused objects described by an xref stream (no object stream). -/
def xrefStmDoc (n : Nat) : ByteArray := mkPdfXS (head3 ++ unusedBodies n) #[]

/-- `n` unused objects inside an object stream. -/
def objStmDoc (n : Nat) : ByteArray := mkPdfXS head3 (unusedBodies n)

/-- `n` link annotations inside an object stream, each fetched by `pageLinks`. -/
def objStmLinksDoc (n : Nat) : ByteArray :=
  mkPdfXS (head3 (s!"/Annots [{gen n fun i => s!"{i + 5} 0 R "}]"))
    ((Array.range n).map fun _ =>
      "<< /Type /Annot /Subtype /Link /Rect [0 0 10 10] /Dest [3 0 R /Fit] >>".toUTF8)

/-- The outline of `n` flat items. -/
def outlineDoc (n : Nat) : ByteArray :=
  page1 smallBox "" (catalogExtra := "/Outlines 6 0 R") (extra :=
    #[s!"<< /Type /Outlines /First 7 0 R /Last {n + 6} 0 R /Count {n} >>".toUTF8] ++
    (Array.range n).map fun i =>
      s!"<< /Title (Item {i}) /Parent 6 0 R {if i > 0 then s!"/Prev {i + 6} 0 R " else ""}{if i + 1 < n then s!"/Next {i + 8} 0 R " else ""}/Dest [3 0 R /Fit] >>".toUTF8)

/-- A broken file (no xref, no trailer) of `n` objects, to run the repair scan. -/
def repairDoc (n : Nat) : ByteArray := Id.run do
  let mut s := "%PDF-1.7\n"
  s := s ++ "1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n"
  s := s ++ "2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n"
  s := s ++ "3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] >>\nendobj\n"
  for i in [0:n] do
    s := s ++ s!"{i + 4} 0 obj\n<< /N {i} >>\nendobj\n"
  return s.toUTF8

/-- `n` highlight marks on page 0 for the writer. -/
def marksOf (n : Nat) : List Write.Annots.Mark :=
  (List.range n).map fun i =>
    let x : Rat := gx i
    let y : Rat := gy i
    { page := 0, kind := .highlight, quads := [Write.Annots.Quad.ofBox x y (x + 10) (y + 10)],
      rect := ⟨x, y, x + 10, y + 10⟩, color := (1, 1, 0), id := i + 1,
      date := "D:20260101000000Z" }

open SafePdf.Shell.App in
/-- A store of `n` highlights on page 0. -/
def storeOf (n : Nat) : Marks.Store := Id.run do
  let mut s : Marks.Store := {}
  for i in [0:n] do
    let x : Rat := ((i % 1000 * 20 : Nat) : Rat)
    let y : Rat := ((i / 1000 * 20 : Nat) : Rat)
    match s.addHighlight 0 .yellow [⟨x, y, x + 10, y + 10⟩] with
    | some (s', _) => s := s'
    | none => pure ()
  return s

open SafePdf.Shell.App in
/-- The XFDF import limits, raised so that the probe sizes are not refused. -/
def bigXfdf : Xfdf.Limits :=
  { maxBytes := 1 <<< 30, maxNodes := 1 <<< 30, maxMarks := 1 <<< 30 }

open SafePdf.Shell.App in
/-- Probes of the shell's own code over a store or an XFDF text. -/
def shellProbes : List Probe := [
  { name := "xfdf-export", entry := "Xfdf.toXfdf", n0 := 200, maxN := 100000,
    setup := fun n => prep (storeOf n) fun s =>
      let x := Xfdf.toXfdf s (fun _ => none) "D:20260101000000Z"
      (x.length > n, x.length) },
  { name := "xfdf-import", entry := "Xfdf.readXfdf", n0 := 200, maxN := 100000,
    setup := fun n => prep (Xfdf.toXfdf (storeOf n) (fun _ => none) "D:20260101000000Z").toUTF8
      fun b => match Xfdf.readXfdf bigXfdf b with
        | .ok rep =>
          let (s, ids, _) := Xfdf.importItems {} rep.items
          (ids.length == n, s.marks.size + 1)
        | .error _ => (false, 0) } ]

/-- The text of a page of `n` glyphs "abab…" (untimed). -/
def abPage (n : Nat) : Except Api.Error Text.PageText := do
  let doc := textPage s!"({String.ofList ((List.range n).map fun i => if i % 2 == 0 then 'a' else 'b')}) Tj"
  let d ← Api.openBytes doc
  Api.pageTextCore d 0

/-- The cells of the reading order of a page of `n` glyphs (the first half of
`PageIndex.ofText`). -/
def searchCellsP (known : Option String := none) : Probe where
  name := "search-cells"
  entry := "Select.cellsOf + cellsHidden"
  n0 := 1000
  maxN := 2000000
  known := known
  setup n := match abPage n with
    | .error _ => pure (pure (false, 0))
    | .ok pt => prep pt fun pt =>
        let cs := Shell.App.Select.cellsOf {} pt.lines
        let hs := Shell.App.Select.cellsHidden {} pt.lines
        (cs.size == n && hs.size == n, cs.size + hs.size + 1)

open SafePdf.Shell.App.Select in
/-- `n` synthetic cells "a", "b", … (untimed). -/
def synthCells (n : Nat) : Array Cell :=
  (Array.range n).map fun i => { text := if i % 2 == 0 then "a" else "b", sep := "", box := default, line := 0 }

open SafePdf.Shell.App.Select in
/-- The normalised search text of `n` cells (the second half of `PageIndex.ofText`). -/
def searchNormP (known : Option String := none) : Probe where
  name := "search-normalize"
  entry := "Select.normChars"
  n0 := 1000
  maxN := 4000000
  known := known
  setup n := prep (synthCells n) fun cs =>
    let hay := normChars cs
    (hay.size == n, hay.size + 1)

open SafePdf.Shell.App.Select in
/-- The hits of two queries ("ab", "a") in a page index of `n` characters "abab…". -/
def searchHitsP (known : Option String := none) : Probe where
  name := "search-hits"
  entry := "Select.PageIndex.hits"
  n0 := 1000
  maxN := 4000000
  known := known
  setup n :=
    let hay : Array (Char × Nat) := (Array.range n).map fun i => (if i % 2 == 0 then 'a' else 'b', i)
    prep ({ cells := #[], hay, lineDirs := #[] } : PageIndex) fun ix =>
      let h1 := ix.hits (normQuery "ab")
      let h2 := ix.hits (normQuery "a")
      (h1.size == n / 2 && h2.size == (n + 1) / 2, h1.size + h2.size + 1)

/-- A list of `n` numbers through the worker protocol's list codec. -/
def workerP : Probe where
  name := "worker-list-decode"
  entry := "Protocol.decodeBody (Codec.list nat)"
  n0 := 1000
  maxN := 4000000
  setup n :=
    let c := Shell.Worker.Protocol.Codec.list Shell.Worker.Protocol.Codec.nat
      Shell.Worker.Protocol.Codec.nat_ne
    let xs := (List.range n).map fun i => i * 1000
    prep (c.enc xs) fun b =>
      match Shell.Worker.Protocol.decodeBody c b with
      | .ok ys => (ys.length == n, ys.length + 1)
      | .error _ => (false, 0)

/-- The probes of this task. -/
def newProbes : List Probe := [
  textP "font-lookups" 200 100000 (fun n =>
    textPage (gen n fun i => s!"/R{i} 10 Tf (a) Tj ") (resources := resDict "Font" n fun _ => "5 0 R"))
    (expect := id),
  renderP "xobject-lookups" 200 100000 (fun n =>
    paintPage (gen n fun i => s!"/R{i} Do ")
      (resources := resDict "XObject" n fun _ => "6 0 R")
      (extra := #[streamBody "/Type /XObject /Subtype /Form /BBox [0 0 1 1]" "0 0 1 1 re f".toUTF8])),
  renderP "extgstate-lookups" 200 100000 (fun n =>
    paintPage (gen n fun i => s!"/R{i} gs 0 0 5 5 re f ")
      (resources := resDict "ExtGState" n fun _ => "<< /CA 0.5 >>")),
  renderP "colorspace-lookups" 200 100000 (fun n =>
    paintPage (gen n fun i => s!"/R{i} cs 0.5 sc 0 0 5 5 re f ")
      (resources := resDict "ColorSpace" n fun _ => "[/CalGray << /WhitePoint [0.95 1 1.09] >>]")),
  textP "distinct-fonts" 100 20000 (fun n =>
    textPage (gen n fun i => s!"/R{i} 10 Tf (a) Tj ")
      (resources := resDict "Font" n fun i => s!"{i + 6} 0 R") (extra := fontObjs n))
    (expect := id),
  openP "objstm-members" 200 1000000 objStmDoc,
  onDoc "objstm-fetch" "Api.pageLinks" 256 2048 objStmLinksDoc fun n d =>
    match Api.pageLinks d 0 with
    | .ok ls => (ls.length == n, ls.length + 1)
    | .error _ => (false, 0),
  openP "xref-stream-entries" 500 2000000 xrefStmDoc,
  onDoc "outline-items" "Api.outline" 500 100000 outlineDoc fun n d =>
    let o := Api.outline d
    (o.length == n, o.length + 1),
  onDoc "dests-names" "Api.pageLinks" 256 2048
    (fun n => page1 smallBox "" (pageExtra := s!"/Annots [{gen n fun i => s!"{i + 6} 0 R "}]")
      (catalogExtra := s!"/Dests << {gen n fun i => s!"/N{i} [3 0 R /Fit] "}>>")
      (extra := (Array.range n).map fun i =>
        s!"<< /Type /Annot /Subtype /Link /Rect [0 0 10 10] /Dest /N{i} >>".toUTF8))
    (fun n d => match Api.pageLinks d 0 with
      | .ok ls => (ls.length == n, ls.length + 1)
      | .error _ => (false, 0)),
  -- 13.31: n links to string-named destinations of a flat `/Names /Dests` tree (one
  -- lookup each; `Nav.pageLinks` shares one name-tree node cache between them)
  onDoc "dests-name-tree" "Nav.pageLinks" 256 65536
    (fun n => page1 smallBox "" (pageExtra := s!"/Annots [{gen n fun i => s!"{i + 7} 0 R "}]")
      (catalogExtra := "/Names << /Dests 6 0 R >>")
      (extra := #[s!"<< /Names [{gen n fun i => s!"(N{i}) [3 0 R /Fit] "}] >>".toUTF8] ++
        (Array.range n).map fun i =>
          s!"<< /Type /Annot /Subtype /Link /Rect [0 0 10 10] /Dest (N{i}) >>".toUTF8))
    (fun n d =>
      if h : 0 < d.doc.pages.size then
        let ls := Doc.Nav.pageLinks d.doc d.limits ⟨0, h⟩
        let found := ls.filter fun l => match l.target with
          | .dest _ => true
          | _ => false
        (ls.length == n && found.length == n, ls.length + found.length + 1)
      else (false, 0)),
  searchCellsP, searchNormP, searchHitsP,
  renderP "inline-images" 200 100000 (fun n =>
    paintPage (gen n fun i => s!"q 5 0 0 5 {gx i} {gy i} cm BI /W 1 /H 1 /BPC 8 /CS /G ID \x00 EI Q ")),
  renderP "path-under-full-q-stack" 500 60000 (fun n =>
    paintPage (gen 255 (fun _ => "q ") ++ "0 0 m " ++ gen n (fun i => s!"{gx i} {gy i} l ") ++ "f")),
  onDoc "write-marks" "Annots.writeMarks" 32 4096 (fun _ => page1 smallBox "")
    (fun n d => match Write.Annots.writeMarks d.limits d.doc (marksOf n) with
      | .ok b => (b.size > 0, b.size)
      | .error _ => (false, 0)),
  openP "repair-scan" 1000 1000000 repairDoc (repaired := true),
  workerP ] ++ shellProbes

/-! ## Probes added by 13.33 -/

/-- `n` link annotations (objects `7 …`) on one page, link `i` naming string destination
`(N{i})` of a flat `/Names /Dests` tree (object 6) of `n` entries. -/
def nameTreeLinksDoc (n : Nat) : ByteArray :=
  page1 smallBox "" (pageExtra := s!"/Annots [{gen n fun i => s!"{i + 7} 0 R "}]")
    (catalogExtra := "/Names << /Dests 6 0 R >>")
    (extra := #[s!"<< /Names [{gen n fun i => s!"(N{i}) [3 0 R /Fit] "}] >>".toUTF8] ++
      (Array.range n).map fun i =>
        s!"<< /Type /Annot /Subtype /Link /Rect [0 0 10 10] /Dest (N{i}) >>".toUTF8)

/-- A flat outline of `n` items (objects `8 …`, outline root 7), item `i` naming string
destination `(N{i})` of a flat `/Names /Dests` tree (object 6) of `n` entries. -/
def nameTreeOutlineDoc (n : Nat) : ByteArray :=
  page1 smallBox "" (catalogExtra := "/Names << /Dests 6 0 R >> /Outlines 7 0 R") (extra :=
    #[s!"<< /Names [{gen n fun i => s!"(N{i}) [3 0 R /Fit] "}] >>".toUTF8,
      s!"<< /Type /Outlines /First 8 0 R /Last {n + 7} 0 R /Count {n} >>".toUTF8] ++
    (Array.range n).map fun i =>
      s!"<< /Title (Item {i}) /Parent 7 0 R {if i + 1 < n then s!"/Next {i + 9} 0 R " else ""}/Dest (N{i}) >>".toUTF8)

/-- `n` pages and `n` page-label ranges: range `i` starts at page `i` with prefix `p{i}-`, so
page `i` is labelled `p{i}-1`. -/
def labelsDoc (n : Nat) : ByteArray :=
  mkPdf (#[
    s!"<< /Type /Catalog /Pages 2 0 R /PageLabels << /Nums [{gen n fun i => s!"{i} << /S /D /P (p{i}-) >> "}] >> >>".toUTF8,
    s!"<< /Type /Pages /Kids [{gen n fun i => s!"{i + 3} 0 R "}] /Count {n} >>".toUTF8] ++
    (Array.range n).map fun _ =>
      "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] >>".toUTF8)

/-- Whether every link of page 0 leads to a page. -/
def allDests (ls : List Api.Link) : Bool :=
  ls.all fun l => match l.target with
    | .page _ _ => true
    | _ => false

/-- The probes of task 13.33: the remaining per-call lookups. -/
def probes1333 : List Probe := [
  -- (e) n links to string-named destinations of a flat name tree, through the public API
  -- (`Api.pageAnnotations` shares one name-tree node cache between the page's annotations)
  onDoc "api-links-name-tree" "Api.pageLinks" 256 2048 nameTreeLinksDoc fun n d =>
    match Api.pageLinks d 0 with
    | .ok ls => (ls.length == n && allDests ls, ls.length + 1)
    | .error _ => (false, 0),
  -- (e) a flat outline of n items naming string destinations of a flat name tree
  onDoc "outline-name-tree" "Api.outline" 256 65536 nameTreeOutlineDoc fun n d =>
    let o := Api.outline d
    let found := o.filter fun it => match it.target with
      | .page _ _ => true
      | _ => false
    (o.length == n && found.length == n, o.length + found.length + 1),
  -- (f) the label of every page of n pages with n label ranges (`pageInfo` per page; the
  -- document's label index walks the tree once and finds every range in one sweep)
  onDoc "page-labels" "Api.pageInfo (every page)" 256 65536 labelsDoc fun n d =>
    let ls := (List.range n).filterMap fun i => match Api.pageInfo d i with
      | .ok inf => some inf.label
      | .error _ => none
    (ls.length == n && ls.getLast? == some s!"p{n - 1}-1",
      ls.foldl (fun a l => a + l.length) 1),
  -- (b) a category dictionary given by reference (`/Font 6 0 R`, `/ExtGState 6 0 R`): one
  -- lookup per operator into a dictionary of n entries
  textP "font-lookups-indirect" 200 100000 (fun n =>
    textPage (gen n fun i => s!"/R{i} 10 Tf (a) Tj ") (resources := "/Font 6 0 R")
      (extra := #[s!"<< {gen n fun i => s!"/R{i} 5 0 R "}>>".toUTF8]))
    (expect := id),
  renderP "extgstate-lookups-indirect" 200 100000 (fun n =>
    paintPage (gen n fun i => s!"/R{i} gs 0 0 5 5 re f ") (resources := "/ExtGState 6 0 R")
      (extra := #[s!"<< {gen n fun i => s!"/R{i} << /CA 0.5 >> "}>>".toUTF8])) ]

/-! ## Probe added by 13.40 -/

open SafePdf.Shell.App in
/-- A store of `n` marks on page 0 as the viewer makes them: in groups of four, a highlight,
its comment (a note on the same quads), a note at a point and free text. Each group writes
three annotations plus the highlight's popup, so `n` marks are `n` annotations (within
`Annot.maxAnnots` for `n ≤ 4096`) and every mark reads back. -/
def saveStoreOf (n : Nat) : Marks.Store := Id.run do
  let mut s : Marks.Store := {}
  for i in [0:n] do
    let x : Rat := ((i / 4 % 50 * 12 : Nat) : Rat)
    let y : Rat := ((i / 200 * 12 % 780 : Nat) : Rat)
    let b : Raster.Geom.Box := ⟨x, y, x + 10, y + 10⟩
    s := match i % 4 with
      | 0 => (s.add 0 .yellow (.highlight [b])).1
      | 1 => (s.addNote 0 .green s!"comment {i}" (.quads [b])).1
      | 2 => (s.addNote 0 .blue s!"note {i}" (.point ⟨x, y⟩)).1
      | _ => (s.add 0 .yellow (.freeText s!"text {i}" ⟨x, y⟩ 10 (0, 0, 255))).1
  return s

open SafePdf.Shell.App in
/-- The probe of task 13.40: the viewer's save of `n` marks on one page (`Save.build`: the
edit plan, the writer, the strict reopen, the read-back and its check). F4 (fuzz finding):
it was cubic in the marks of a page. -/
def saveMarksP : Probe :=
  onDoc "save-marks" "Save.build" 32 2048 (fun _ => page1 "[0 0 612 792]" "") fun n d =>
    match Save.build d.limits d.doc (saveStoreOf n) "D:20260101000000Z" ByteArray.empty with
    | .ok (out, got, k) => (got.length == n && k == n && out.size > d.doc.file.bytes.size, out.size)
    | .error _ => (false, 0)

/-! ## Probe added by 13.39 -/

/-- `v` as 8 hex digits. -/
def hex8 (v : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 (v % 4294967296))
  String.ofList (List.replicate (8 - s.length) '0') ++ s

/-- A ToUnicode CMap of `n` entries over 4-byte codes: entry `i` covers code `4i` (every fourth
entry a `bfchar`, the others a two-code `bfrange`), and `n` codes, one in each entry in a
scattered order. -/
def cmapOf (n : Nat) : ByteArray × List UInt8 :=
  let body := gen n fun i =>
    if i % 4 == 0 then s!"1 beginbfchar <{hex8 (4 * i)}> <0041> endbfchar\n"
    else s!"1 beginbfrange <{hex8 (4 * i)}> <{hex8 (4 * i + 1)}> <0042> endbfrange\n"
  let cm := "1 begincodespacerange <00000000> <FFFFFFFF> endcodespacerange\n" ++ body
  let codes := (List.range n).flatMap fun j => (be 4 (4 * (j * 7919 % n))).toList
  (cm.toUTF8, codes)

/-- The probe of task 13.39 (fuzz findings F2, F3): a ToUnicode CMap of `n` entries parsed
(`CMap.parse`, which was quadratic in the entries) and `n` codes decoded with it
(`CMap.decode`, which scanned every `bfrange` per code). `n` codes of 4 bytes are also `n`
codespace tests. Every code must be mapped. -/
def cmapEntriesP : Probe where
  name := "cmap-entries"
  entry := "CMap.parse + CMap.decode"
  n0 := 1000
  maxN := 65536
  setup n :=
    let (bytes, codes) := cmapOf n
    prep (bytes, codes) fun (bytes, codes) =>
      let m := Font.CMap.parse bytes
      let d := m.decode codes
      let mapped := d.foldl (fun k (_, t) => if t.isSome then k + 1 else k) 0
      (d.length == n && mapped == n && !m.truncated, mapped + m.ranges.length + 1)

/-! ## Probe added by 13.47 -/

/-- The probe of task 13.47 (fuzz finding F6): `n` unterminated literal strings `(` through every
lexer caller that resumes after a lexer error. Each one used to be scanned to the end of the
input: `CMap.tokenize` (resumes one byte later; the F6 shape ` stream(UNI_PA` and `n` nested `(`
closed by one `)`), `Content.Ops.tokenize` (a failed inline image dictionary resumes after `EI`:
a key, and an array value, that start an unterminated string) and the `objects` view's header
scan (`Objects.discover`, which skips one byte). -/
def unterminatedP : Probe where
  name := "unterminated-literals"
  entry := "CMap.tokenize, Ops.tokenize, Objects.discover"
  n0 := 1000
  maxN := 1000000
  setup n :=
    let f6 := ("begincmap 1 beginbfchar" ++ gen n fun _ => " stream(UNI_PA").toUTF8
    let nested := ("begincmap " ++ gen n (fun _ => "(") ++ ")").toUTF8
    let bi := (gen n fun i => if i % 2 == 0 then "BI ( EI\n" else "BI /K [ ( EI\n").toUTF8
    let opens := (gen n fun _ => "(").toUTF8
    prep (f6, nested, bi, opens) fun (f6, nested, bi, opens) =>
      let t1 := (Font.CMap.tokenize f6).length
      let t2 := (Font.CMap.tokenize nested).length
      let r := Content.Ops.tokenize {} bi
      let d := (Shell.Views.Objects.discover {} opens).size
      (t1 == 2 * n + 3 && t2 == 2 && r.ops.size == 0 && r.warnings == n && d == 0,
        t1 + t2 + r.warnings + d + 1)

/-! ## Probes added by 13.48 -/

/-- The first probe of task 13.48: one `bfchar` block mapping the same code `n` times (the last
copy to a different text), parsed (`CMap.parse`, whose `Array.qsort` table build was quadratic
in equal keys) and the code decoded. The last copy must win, in a one-entry table. -/
def cmapDuplicatesP : Probe where
  name := "cmap-duplicates"
  entry := "CMap.parse + CMap.decode"
  n0 := 1000
  maxN := 65536
  setup n :=
    let body := s!"{n} beginbfchar\n" ++ gen (n - 1) (fun _ => "<0041> <0042>\n") ++
      "<0041> <0043>\nendbfchar\n"
    prep body.toUTF8 fun bytes =>
      let m := Font.CMap.parse bytes
      let d := m.decode [0, 0x41]
      (d == [([0, 0x41], some "C")] && m.table.size == 1 && m.chars.length == n && !m.truncated,
        m.chars.length + m.table.size)

/-- The second probe of task 13.48 (found by 13.47, the fuzz recipe `sections`): `n` identical
one-entry `bfchar` sections after a ToUnicode preamble, parsed and the whole input decoded with
the result, as the `fonts`/`cmap` fuzz entry point does. -/
def cmapSectionsP : Probe where
  name := "cmap-sections"
  entry := "CMap.parse + CMap.decode"
  n0 := 1000
  maxN := 65536
  setup n :=
    let pre := "/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n\
      /CMapType 2 def\n1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n"
    let post := "endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n"
    let bytes := (pre ++ gen n (fun _ => "1 beginbfchar <01> <41> endbfchar\n") ++ post).toUTF8
    prep bytes fun bytes =>
      let m := Font.CMap.parse bytes
      let d := m.decode bytes.toList
      (m.lookup [1] == some "A" && m.table.size == 1 && m.chars.length == n && !m.truncated &&
        d.length * 2 ≥ bytes.size, d.length + m.chars.length)

/-! ## Probe added by 13.45 -/

open SafePdf.Shell.App in
/-- `n` marks as a file gives them back (ids `3i + 7`, 64 to a page): in groups of four a
highlight, its comment (a note on the same quads), a note at a point and free text, none of them
red. -/
def loadMarksOf (n : Nat) : List Marks.Mark := (List.range n).map fun i =>
  let x : Rat := ((i / 4 % 50 * 12 : Nat) : Rat)
  let y : Rat := ((i / 200 * 12 % 780 : Nat) : Rat)
  let b : Raster.Geom.Box := ⟨x, y, x + 10, y + 10⟩
  let id := 3 * i + 7
  let page := i / 64
  match i % 4 with
  | 0 => ⟨id, page, .yellow, .highlight [b]⟩
  | 1 => ⟨id, page, .green, .note s!"comment {i}" (.quads [b])⟩
  | 2 => ⟨id, page, .blue, .note s!"note {i}" (.point ⟨x, y⟩)⟩
  | _ => ⟨id, page, .yellow, .freeText s!"text {i}" ⟨x, y⟩ 10 (0, 0, 255)⟩

open SafePdf.Shell.App in
/-- The probe of task 13.45: `n` saved marks loaded (`Store.load`, which restored them one by
one, each filtering the store), then all of them restored again recoloured (`Store.restoreAll`)
as one undoable edit, the bookkeeping the viewer reads after it (`pending`, `dirty`), whether
the first page's notes are comments (`isComment`, asked per drawn note), and the undo back to
the file's state. Every mark must be changed after the restore, and clean again after the
undo. -/
def storeLoadP : Probe where
  name := "store-load"
  entry := "Store.load + restoreAll + pending + isComment + undo"
  n0 := 1000
  maxN := 1048576
  setup n :=
    let ms := loadMarksOf n
    let red := ms.map fun m => { m with color := .red }
    prep (ms, red) fun (ms, red) =>
      let s0 := Marks.Store.load ms
      let s1 := s0.restoreAll red
      let h := (Marks.History.start s0.marks).record s1.marks
      let comments := (s1.marks.toList.take 64).filter s1.isComment |>.length
      match h.undo s1 with
      | some (_, s2) =>
        (s0.marks.size == n && s1.marks.size == n && s1.pending == n && s1.dirty &&
          comments == 16 && !s2.dirty && s2.pending == 0,
          s1.pending + comments + s1.nextId)
      | none => (false, 0)

/-! ## Probes added by 13.52

Memory (not timed here; measured with `/usr/bin/time -v` on a scratch driver): the literal-end
table of 13.47 held one `Nat` per input byte in a growing `Array`, and the first unterminated
string, lexed with `next` before the table is armed, built the decoded list of every byte to the
end of the input. 64 MiB of `(` through `CMap.tokenize` (and through `Objects.discover`) peaked
at 3.2 GB resident. Task 13.52 packs the table into 32-bit words in a `ByteArray` allocated once
(`Lex.rd32`/`Lex.wr32`) and answers that first string with an allocation-free scan
(`Lex.nextU`): 341 MB (input 64 MiB + table 256 MiB); at the 256 MiB stream limit the table is
1 GiB. -/

/-- The first probe of task 13.52: malformed numbers. A run of `n` `+` ended by `5` (the run's
last suffix `+5` is a number) and a run `1.2.3.3…` of `2n + 3` bytes (only its suffix `3.3` is a
number) through `CMap.tokenize` and the `objects` view's header scan, which resumed one byte after
each `badNumber` and so re-read the rest of the run once per byte. The CMap tokenizer charges one
token per skipped position, so `3 × 2n` stays below `maxTokens`. -/
def badRunsP : Probe where
  name := "bad-number-runs"
  entry := "CMap.tokenize, Objects.discover"
  n0 := 1000
  maxN := 131072
  setup n :=
    let b := ("begincmap " ++ gen n (fun _ => "+") ++ "5 1.2" ++ gen n (fun _ => ".3") ++
      " endcmap").toUTF8
    prep b fun b =>
      let t := Font.CMap.tokenize b
      let d := (Shell.Views.Objects.discover {} b).size
      (t.length == 4 && t[1]? == some (.int 5) && d == 0, t.length + d + 1)

/-- The second probe of task 13.52: `n` failed object headers `1 0 obj (` through the `objects`
view. Each failed parse scanned the unterminated string to the end of the input (twice: the parse
and the resume check); once armed, the scan parses with the literal-end table. -/
def failedHeadersP : Probe where
  name := "failed-headers"
  entry := "Objects.discover"
  n0 := 1000
  maxN := 1000000
  setup n :=
    prep (gen n fun _ => "1 0 obj (").toUTF8 fun b =>
      let d := Shell.Views.Objects.discover {} b
      let errs := d.foldl (fun k f => match f.outcome with | .err _ => k + 1 | .ok _ => k) 0
      (d.size == n && errs == n, d.size + errs)

/-! ## Probe added by 13.55 -/

open SafePdf.Shell.App in
/-- `n` marks on page 0 (ids `i + 1`, every box distinct): in groups of four a highlight, its
comment (a note on the same quads), a note at a point and free text. -/
def pageMarksOf (n : Nat) : List Marks.Mark := (List.range n).map fun i =>
  let x : Rat := ((i / 4 % 50 * 12 : Nat) : Rat)
  let y : Rat := ((i / 200 * 12 : Nat) : Rat)
  let b : Raster.Geom.Box := ⟨x, y, x + 10, y + 10⟩
  match i % 4 with
  | 0 => ⟨i + 1, 0, .yellow, .highlight [b]⟩
  | 1 => ⟨i + 1, 0, .green, .note s!"comment {i}" (.quads [b])⟩
  | 2 => ⟨i + 1, 0, .blue, .note s!"note {i}" (.point ⟨x, y⟩)⟩
  | _ => ⟨i + 1, 0, .yellow, .freeText s!"text {i}" ⟨x, y⟩ 10 (0, 0, 255)⟩

open SafePdf.Shell.App in
/-- The probe of task 13.55: drawing and listing a page of `n` marks. The first half of the
marks is saved (every third of them recoloured, so saved and changed), the second half new.
Timed: what the Tk viewer's `drawOverlay`/`drawMarks` and the macOS `FfiMarks.list` compute
before the per-mark output — the facts once (`Store.markFacts` with `Xfdf.CommentIndex`, and the
changed ids as a set) and then, for every mark of the page, whether it is saved, a comment and
changed (they asked `Store.isSaved`, a scan of `saved`, and `Store.isComment`, a scan of the
page, per mark) — and bib-lean's send and load of the same page (`Annots.bodyOf`, whose
`neutralOfMark` scanned the store per mark, and `Annots.mergeStored` of the sent elements, which
ran `find?`, `restore` and `noteOn` per element). Checked: the counts, the facts against
`Store.isSaved`/`isComment` on the first 64 marks, and the merge giving back `n` marks. -/
def marksPageP : Probe where
  name := "marks-page"
  entry := "markFacts (drawMarks, FfiMarks.list) + Annots.bodyOf + mergeStored"
  n0 := 1000
  maxN := 262144
  setup n :=
    let ms := pageMarksOf n
    let half := ms.take (n / 2)
    let changedMs := half.filter (·.id % 3 == 0)
    let s := ((Marks.Store.load half).restoreAll (changedMs.map ({ · with color := .red }))).restoreAll
      (ms.drop (n / 2))
    let info (_ : Nat) : BibLean.Annots.PageInfo := ⟨⟨0, 0, 612, 792⟩, #[]⟩
    let stored := match BibLean.Http.parseJson (BibLean.Annots.bodyOf info s #[]).toUTF8 with
      | .ok (.arr xs) => xs
      | _ => #[]
    let expSaved := half.length
    let expComments := (ms.filter fun m => m.isNote && m.quads.length == 1).length
    let expChanged := changedMs.length
    prep (s, stored) fun (s, stored) =>
      let f := s.markFacts (Xfdf.CommentIndex.ofStore s).commentOf
      let changed : Std.TreeSet Nat compare := s.changedSaved.foldl (fun t m => t.insert m.id) ∅
      let (sv, cm, ch) := (s.onPage 0).foldl (fun (a, b, c) m =>
        (a + (if f.isSaved m.id then 1 else 0), b + (if f.isComment m then 1 else 0),
          c + (if f.isSaved m.id && changed.contains m.id then 1 else 0))) (0, 0, 0)
      let agree := (s.marks.toList.take 64).all fun m =>
        f.isSaved m.id == s.isSaved m.id && f.isComment m == s.isComment m
      let body := BibLean.Annots.bodyOf info s #[]
      let (s2, other) := BibLean.Annots.mergeStored stored {}
      (sv == expSaved && cm == expComments && ch == expChanged && agree &&
          s2.marks.size == n && other.isEmpty && stored.size == 3 * n / 4,
        sv + cm + ch + body.length + s2.marks.size)

/-! ## Notes and probes added by 13.56

Memory (not timed here; peak resident set from `/usr/bin/time -v` on compiled binaries, never
through `lake env`, which reports Lake's own memory):

* **Unterminated literal string on the ordinary parser path.** `ObjParse.parseObject` and
  `Content.Ops.tokenize` on `(` followed by 256 MiB without `)`: 6.58 GB before (the lexer's
  `next` built the decoded list of every byte to the end of the input, about 25 bytes of heap per
  input byte), 277 MB after (the input itself plus the runtime): the `@[csimp]` lemmas
  `Lex.next_eq_nextU` / `Lex.tokenAt_eq_tokenAtU` make every compiled caller run the
  allocation-free scan of 13.52. `Api.openBytes` on a file whose only object is such a string,
  64 MiB: 1.67 GB before, 80 MB after.
* **One huge subpath stroked** (`Tests/adversarial/long-stroke.pdf`, 1,000,000 `l` segments, one
  `S`; `inspect raster`): 478 MB / 0.71 s before (the subpath was flattened and given all its
  chords before its first edge was charged), 218 MB / 0.52 s after, the same as the fill of that
  path (`long-path.pdf`, 218 MB): `Stroke.streamS` strokes each chord as the path is walked
  (`Stroke.strokeDPathC_eq_strokeDPathS`). Dashed paths still collect their chords first (they
  need the dash estimate of every subpath).
* **The same path stroked with a shading or a tiling pattern**: 750 MB / 1.0 s before (the whole
  outline was built before its fill was measured), 219 MB / 0.52 s after: `Shading.renderPatternStroke`
  and `Tiling.renderTilingStroke` build the outline against the room (`Clip.strokeFillR`).

The probes below check that both strokes stay linear in time. -/

/-- An axial shading pattern (object 6 of `page1`). -/
def axialPattern : ByteArray :=
  ("<< /PatternType 2 /Shading << /ShadingType 2 /ColorSpace /DeviceRGB /Coords [0 0 200 0] " ++
    "/Function << /FunctionType 2 /Domain [0 1] /C0 [1 0 0] /C1 [0 0 1] /N 1 >> >> >>").toUTF8

/-- The probes of task 13.56: one subpath of `n` segments stroked once, with a colour and with a
shading pattern (streamed chord by chord, the outline built against the room). -/
def probes1356 : List Probe := [
  renderP "long-subpath-stroke" 500 1000000 (fun n =>
    paintPage ("0 0 1 RG 5 5 m " ++ gen n (fun i => s!"{gx i} {gy i} l ") ++ "S")),
  renderP "pattern-stroke" 500 1000000 (fun n =>
    paintPage ("/Pattern CS /P0 SCN 5 5 m " ++ gen n (fun i => s!"{gx i} {gy i} l ") ++ "S")
      "/Pattern << /P0 6 0 R >>" (extra := #[axialPattern]))]

/-! ## Probe added by 13.35

A tiling pattern cell whose `/XObject` category is given by reference (`/XObject 7 0 R`, a
dictionary of `n` entries): the cell runs `n` `Do` operators, one lookup each. Cells,
Type 3 charprocs and annotation appearances now run in frames built by `Frame.mkC`, so the
category is resolved and indexed once per cell instead of once per lookup. -/

/-- The tiling pattern of `patternCellP` (object 6 of `page1`): a 10 × 10 cell drawing
`/R{i} Do` for every `i < n`, its `/XObject` category the dictionary object 7. -/
def xobjCellPattern (n : Nat) : ByteArray :=
  streamBody ("/PatternType 1 /PaintType 1 /TilingType 1 /BBox [0 0 10 10] /XStep 10 " ++
      "/YStep 10 /Resources << /XObject 7 0 R >>")
    (gen n fun i => s!"/R{i} Do ").toUTF8

/-- `n` lookups into an indirect `/XObject` category from inside a tiling pattern cell. -/
def patternCellP : Probe :=
  renderP "pattern-cell-xobject-indirect" 200 50000 fun n =>
    paintPage "/Pattern cs /P0 scn 0 0 200 200 re f" "/Pattern << /P0 6 0 R >>"
      (extra := #[xobjCellPattern n, s!"<< {gen n fun i => s!"/R{i} 8 0 R "}>>".toUTF8,
        streamBody "/Type /XObject /Subtype /Form /BBox [0 0 1 1]" "0 0 1 1 re f".toUTF8])

/-! ## Probe added by 13.61

One number token of `n` digits (`0.777…7`). Before task 13.61 the lexer built its mantissa digit
by digit (`O(n²)`: `inspect pages` 3.6 s at 100k digits, 66 s at 400k); now a number run longer
than `maxNumberLen` bytes is a `badNumber` after at most `maxNumberLen + 1` bytes of it
(`Lex.tokenOfF`), and a caller that resumes after the error jumps over the run's too-long
suffixes at once (`Lex.badEnd`). -/

/-- The probe of task 13.61: an `n`-digit number in a page's `/CropBox` (`Api.openBytes`
refuses the document with the lexer error; the `objects` view's scan reports the one failed
object), as a content stream operand (`Ops.tokenize`: one warning, the three operators kept) and
in a CMap program (`CMap.tokenize`: the run's last `maxNumberLen` digits are a number; one token
of fuel is charged per skipped position, so `2n` stays below `CMap.maxTokens`). -/
def longNumberP : Probe where
  name := "long-number"
  entry := "Api.openBytes, Objects.discover, Ops.tokenize, CMap.tokenize"
  n0 := 20000
  maxN := 400000
  setup n :=
    let num := "0." ++ String.ofList (List.replicate n '7')
    let doc := page1 "[0 0 612 792]" "q 10 10 m Q" (pageExtra := s!"/CropBox [0 0 612 {num}]")
    let content := s!"q {num} 10 m Q".toUTF8
    let cmap := s!"begincmap {num} endcmap".toUTF8
    let tail := String.ofList (List.replicate maxNumberLen '7')
    prep (doc, content, cmap) fun (doc, content, cmap) =>
      let refused := match Api.openBytes doc {} with
        | .error (.pdf (.malformed _ _)) => true
        | _ => false
      let ds := Shell.Views.Objects.discover {} doc
      let errs := ds.foldl (fun k f => match f.outcome with | .err _ => k + 1 | .ok _ => k) 0
      let r := Content.Ops.tokenize {} content
      let t := Font.CMap.tokenize cmap
      (refused && ds.size == 5 && errs == 1 && r.ops.size == 3 && r.warnings == 1 &&
          t.length == 3 && t[1]? == some (.int tail.toNat!),
        ds.size + errs + r.ops.size + t.length)

/-! ## Probe added by 13.58

**A long dashed stroke.** A dashed path used to be flattened whole and given every chord before
its first edge was charged (the dash budget needs every subpath's length estimate). Memory (peak
resident set of `inspect FILE raster`, binaries run directly) on the `long-stroke.pdf` zig-zag
(1,000,000 `l` segments) with a dash: `[2000 1000] 0 d` (dash walk, estimate 92,224 steps)
459 MB / 1.03 s before, 219 MB / 1.39 s after; `[3 2] 0 d` (estimate above `maxDashSteps`, stroked
solid) 478 MB / 0.92 s before, 219 MB / 0.90 s after. `Stroke.strokeDPathS` (run for
`strokeDPathC` by its `@[csimp]` lemma) sums the estimates in a first pass without storing chords
(`lenScan`) and walks the dashes chord by chord (`streamD`); the price is computing each chord's
geometry three times. The probe checks that the streamed dash walk stays linear: one subpath of
`n` segments (about 15.4 units each) dashed `[600 200]`, so its estimate (about `n / 26` steps,
77,000 at `n` = 2,000,000) stays within `maxDashSteps` and the walk runs at every size. -/

/-- The probe of task 13.58: one subpath of `n` segments stroked dashed (streamed dash walk). -/
def probes1358 : List Probe := [
  renderP "long-dashed-stroke" 500 1000000 (fun n =>
    paintPage ("0 0 1 RG [600 200] 0 d 5 5 m " ++ gen n (fun i => s!"{gx i} {gy i} l ") ++ "S"))]

/-! ## Probe added by 13.60

**The writer on pages in an object stream.** The writer's planning fetched each page through the
file's plain fetch (`OpenDoc.getObject`), which decodes the page's object stream at every call:
`writeMarks` with 16,000 marks over the 7,500 pages of `Tests/adversarial/objstm-pages.pdf`
took 34 s (one container decode per page). The probe: `n` pages, the page tree and all pages
in one object stream (the catalog, object 1, is a plain object; the page tree is object 3,
pages `4 … n + 3`), one highlight on each page, so `writeMarks` plans `n` pages. -/

/-- `n` pages in one object stream (catalog plain, page tree and pages packed). -/
def objStmPagesDoc (n : Nat) : ByteArray :=
  mkPdfXS #["<< /Type /Catalog /Pages 3 0 R >>".toUTF8]
    (#[s!"<< /Type /Pages /MediaBox [0 0 200 200] /Count {n} /Kids [{gen n fun i => s!"{i + 4} 0 R "}] >>".toUTF8] ++
      (Array.range n).map fun _ => "<< /Type /Page /Parent 3 0 R >>".toUTF8)

/-- One highlight on each of the pages `0 … n - 1`. -/
def marksPerPage (n : Nat) : List Write.Annots.Mark :=
  (List.range n).map fun i =>
    { page := i, kind := .highlight, quads := [Write.Annots.Quad.ofBox 10 10 20 20],
      rect := ⟨10, 10, 20, 20⟩, color := (1, 1, 0), id := i + 1, date := "D:20260101000000Z" }

/-- The probe of task 13.60: `writeMarks` with one mark on each of `n` pages held in one object
stream. -/
def writeMarksObjStmP : Probe :=
  onDoc "write-marks-objstm" "Annots.writeMarks" 256 65536 objStmPagesDoc fun n d =>
    if d.doc.pages.size == n then
      match Write.Annots.writeMarks d.limits d.doc (marksPerPage n) with
      | .ok b => (b.size > 0, b.size)
      | .error _ => (false, 0)
    else (false, 0)

/-! ## Probe added by 13.64

One keyword and one name of `n` bytes. Before task 13.64 the lexer built a `List UInt8` of the
whole run (about 24 bytes of heap per input byte; peak resident set of `inspect FILE pages` on a
64 MiB keyword or name in a page dictionary 1.67 GB). Now a keyword longer than `maxKeywordLen`
or a name whose run is longer than `maxNameLen` bytes is a `badNumber` after at most 256 bytes of
it (`Lex.tokenOfF`, `Lex.regularFor`), and a caller that resumes after the error jumps over the
run's too-long suffixes at once (`Lex.badEnd`). -/

/-- The probe of task 13.64: an `n`-byte name and an `n`-byte keyword in a page dictionary
(`Api.openBytes` refuses the document with the lexer error; the `objects` view's scan reports the
one failed object), as content stream tokens (`Ops.tokenize`: one warning each, the three
operators kept) and in a CMap program (`CMap.tokenize`: the run's last `maxKeywordLen` bytes are
a keyword; one token of fuel is charged per skipped position, so `2n` stays below
`CMap.maxTokens`). -/
def longTokensP : Probe where
  name := "long-keyword-name"
  entry := "Api.openBytes, Objects.discover, Ops.tokenize, CMap.tokenize"
  n0 := 20000
  maxN := 400000
  setup n :=
    let kw := String.ofList (List.replicate n 'k')
    let doc := page1 "[0 0 612 792]" "q 10 10 m Q" (pageExtra := s!"/X /{kw} /Y {kw}")
    let content := s!"q /{kw} {kw} 10 10 m Q".toUTF8
    let cmap := s!"begincmap {kw} endcmap".toUTF8
    let tail := String.ofList (List.replicate maxKeywordLen 'k')
    prep (doc, content, cmap) fun (doc, content, cmap) =>
      let refused := match Api.openBytes doc {} with
        | .error (.pdf (.malformed _ _)) => true
        | _ => false
      let ds := Shell.Views.Objects.discover {} doc
      let errs := ds.foldl (fun k f => match f.outcome with | .err _ => k + 1 | .ok _ => k) 0
      let r := Content.Ops.tokenize {} content
      let t := Font.CMap.tokenize cmap
      (refused && ds.size == 5 && errs == 1 && r.ops.size == 3 && r.warnings == 2 &&
          t.length == 3 && t[1]? == some (.keyword tail.toUTF8.toList),
        ds.size + errs + r.ops.size + t.length)

/-! ## Probe added by 13.66

**Save with one mark on each of `n` pages.** The save path's edit build (`Annots.buildEditsAt`,
`editPages`) filtered the added marks, the superseded marks and the removals once per changed
page (pages × marks, reachable through an XFDF import with many marks), and the cap check's
`editCount` read an indirect `/Annots` array through the file's plain fetch, which decoded the
page's object stream once per page. `Save.build` with one highlight on each of 4,000 pages held,
with their empty `/Annots` arrays, in one object stream: 14.3 s before, 0.46 s after. The probe:
`n` pages and their indirect `/Annots` arrays in one object stream (catalog plain, object 1;
page tree object 3; pages `4 … n + 3`; arrays `n + 4 … 2n + 3`), a store with one highlight on
each page, `Save.build`. -/

/-- `n` pages and their indirect, empty `/Annots` arrays in one object stream. -/
def objStmAnnotsDoc (n : Nat) : ByteArray :=
  mkPdfXS #["<< /Type /Catalog /Pages 3 0 R >>".toUTF8]
    (#[s!"<< /Type /Pages /MediaBox [0 0 200 200] /Count {n} /Kids [{gen n fun i => s!"{i + 4} 0 R "}] >>".toUTF8] ++
      ((Array.range n).map fun i => s!"<< /Type /Page /Parent 3 0 R /Annots {n + 4 + i} 0 R >>".toUTF8) ++
      ((Array.range n).map fun _ => "[]".toUTF8))

open SafePdf.Shell.App in
/-- A store with one highlight on each of the pages `0 … n - 1`. -/
def pageStoreOf (n : Nat) : Marks.Store := Id.run do
  let mut s : Marks.Store := {}
  for i in [0:n] do
    s := (s.add i .yellow (.highlight [⟨10, 10, 20, 20⟩])).1
  return s

open SafePdf.Shell.App in
/-- The probe of task 13.66: `Save.build` with one highlight on each of `n` pages whose
dictionaries and `/Annots` arrays are in one object stream. -/
def saveMarksPagesP : Probe :=
  onDoc "save-marks-pages" "Save.build" 256 65536 objStmAnnotsDoc fun n d =>
    if d.doc.pages.size == n then
      match Save.build d.limits d.doc (pageStoreOf n) "D:20260101000000Z" ByteArray.empty with
      | .ok (out, got, k) => (got.length == n && k == n && out.size > d.doc.file.bytes.size, out.size)
      | .error _ => (false, 0)
    else (false, 0)

/-! ## Probe added by 13.c4 -/

/-- A one-page document whose content stream's `/Length` is a reference to the stream object
itself (as `Tests/adversarial/length-self-ref.pdf`, the host of the 13.c4 fuzz case; it opens
strictly, only the content stream fails). -/
def lengthSelfRefDoc : ByteArray :=
  mkPdf #[
    "<< /Type /Catalog /Pages 2 0 R >>".toUTF8,
    "<< /Type /Pages /Kids [3 0 R] /Count 1 >>".toUTF8,
    ("<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 4 0 R " ++
      "/Resources << /Font << /F1 5 0 R >> >> >>").toUTF8,
    "<< /Length 4 0 R >>\nstream\nBT /F1 24 Tf 72 700 Td (Hello) Tj ET\nendstream".toUTF8,
    "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>".toUTF8]

/-- The unit of the long free text: one Latin-1 letter, two characters outside Windows-1252
(one outside the BMP) and a space. -/
def longTextUnit : String := "ü✓漢😀 "

/-- Most nanoseconds `Save.build` may spend per character of the long free text (on top of
the ratio test). Task 13.c4: every character outside Latin-1 searched the Adobe Glyph List up
to 32 times (`Annot.win1252Spec`), about 110 µs per such character, so a 426,666-character
text took 50–80 s; with the table (`Annot.win1252`) a character costs about 5 µs. The ratio
test cannot see a linear constant, hence this bound. -/
def longTextNsPerChar : Nat := 30000

open SafePdf.Shell.App in
/-- The probe of task 13.c4: `Save.build` of one free-text mark of `n` units `longTextUnit`
on the `/Length` self-reference host. The timed action also fails (`ok` false) when one run
spends more than `longTextNsPerChar` per character. -/
def saveLongTextP : Probe where
  name := "save-long-text"
  entry := "Save.build"
  n0 := 256
  maxN := 262144
  setup n := match Api.openBytes lengthSelfRefDoc {} with
    | .error _ => pure (pure (false, 0))
    | .ok d => do
      let text := String.join (List.replicate n longTextUnit)
      let chars := text.length
      let s := (({} : Marks.Store).add 0 .yellow (.freeText text ⟨72, 700⟩ 12 (0, 0, 255))).1
      let act ← prep (d, s) fun (d, s) =>
        match Save.build d.limits d.doc s "D:20260101000000Z" ByteArray.empty with
        | .ok (out, got, k) =>
          (got.length == 1 && k == 1 && out.size > d.doc.file.bytes.size + text.utf8ByteSize, out.size)
        | .error _ => (false, 0)
      return do
        let t0 ← IO.monoNanosNow
        let (ok, v) ← act
        let t1 ← IO.monoNanosNow
        return (ok && t1 - t0 ≤ longTextNsPerChar * chars, v)


/-! ## Probe added by 13.67b

**Long strings.** A string token used to be decoded into a `List UInt8` (24 bytes of heap per
decoded byte, plus the reversed accumulator), so one large string in a page dictionary made the
whole document cost 25 bytes per byte. Strings are now `ByteArray`s (`Token.litString`,
`Token.hexString`, `PdfObject.string`), decoded by `Lex.tokenOfS` into an array pre-sized from an
allocation-free scan (`Lex.litEnd`, `Lex.hexEnd`). Memory (peak resident set of `inspect FILE
VIEW`, binaries run directly) for a 64 MiB string in a page dictionary: literal `(lll…)`
1,670,048 KB (`pages`) / 1,670,944 KB (`text`) / 1,670,960 KB (`raster`) before, about 205 MB
after; hex `<444…>` (32 MiB decoded) 884,496 / 885,040 / 890,192 KB before, about 205 MB after;
the same file without the string costs about 203 MB (the input and the runtime). A string shown
in a content stream still goes through the list-based `TextPart.str` (follow-up 13.67c).

The probe: a literal string of `n` bytes and a hex string of `n` digits in a page dictionary
(`Api.openBytes` accepts the document; `ObjParse.parseObject` on the dictionary gives payloads
of `n` and `n / 2` bytes) and as `Tj` operands in a content stream (`Ops.tokenize`: two text
operators, no warning). -/

/-- The probe of task 13.67b: an `n`-byte literal string and an `n`-digit hex string in a page
dictionary and in a content stream. -/
def longStringP : Probe where
  name := "long-string-payload"
  entry := "Api.openBytes, ObjParse.parseObject, Ops.tokenize"
  n0 := 100000
  maxN := 8000000
  setup n :=
    let lit := "(" ++ String.ofList (List.replicate n 'l') ++ ")"
    let hex := "<" ++ String.ofList (List.replicate n '4') ++ ">"
    let dict := s!"<< /X {lit} /Y {hex} >>".toUTF8
    let doc := page1 "[0 0 612 792]" "q 10 10 m Q" (pageExtra := s!"/X {lit} /Y {hex}")
    let content := s!"BT /F1 12 Tf {lit} Tj {hex} Tj ET".toUTF8
    prep (doc, dict, content) fun (doc, dict, content) =>
      let opened := match Api.openBytes doc {} with
        | .ok d => d.pageCount == 1
        | .error _ => false
      let sizes := match ObjParse.parseObject {} dict 0 with
        | .ok (.dict [(_, .string a), (_, .string b)], _) => (a.size, b.size)
        | _ => (0, 0)
      let r := Content.Ops.tokenize {} content
      (opened && sizes == (n, n / 2) && r.ops.size == 5 && r.warnings == 0,
        sizes.1 + sizes.2 + r.ops.size)


/-! ## Probe added by 13.67c

**Shown strings.** 13.67b left the strings a content stream shows as lists: `Interp.lastString?`
and `textPart?` turned the payload into a `List UInt8` for `TextPart.str` even when no font was
set and nothing was shown, so a 64 MiB literal string in a content stream cost 1,726,800 KB
(`text`) / 1,740,768 KB (`raster`), hex (32 MiB decoded) 906,272 / 919,904 KB. `TextPart.str`
now carries the packed payload; `Text.advanceFn` sums one- and two-byte code advances by index
(`advanceFn_eq_impl`), `SplitKind.codesOf` builds the codes from the array
(`codesOf_eq_impl`), `Api.textStringOf` decodes from the array onto one `String`
(`textStringOf_eq_impl`), the printer spells a string in one pass (`tokBytes_eq_fast`), and the
`objects` view renders strings from the payload (text form: strings over 65,536 bytes show a
256-byte prefix and their length; the JSON form is written piece by piece). Peak resident
set after: 270,480 / 273,552 KB (literal), 238,224 / 240,784 KB (hex); the same file with a
64 MiB comment instead of the string costs 204,944 KB, so the string now adds its payload only.
The `objects` view of a 64 MiB literal string in a page dictionary: 204,960 KB (text and
JSON).

The probe: a page whose content stream shows an `n`-byte literal string without a font
(`Api.pageText`: no glyph), `advanceFn` of the string with a one-byte font (`n` codes of
Times-Roman `l`, 278/1000 each), `Api.textStringOf` of it (`n` characters), the printer
(`2n + 2` bytes) and the `objects` view's JSON value (`2n + 4` characters). -/

/-- The probe of task 13.67c: an `n`-byte string shown in a content stream, advanced, decoded,
printed and rendered. -/
def shownStringP : Probe where
  name := "long-string-shown"
  entry := "Api.pageText, Text.advanceFn, Api.textStringOf, Print.printObj, Objects.jsonValue"
  n0 := 100000
  maxN := 8000000
  setup n :=
    let lit := "(" ++ String.ofList (List.replicate n 'l') ++ ")"
    let doc := page1 "[0 0 612 792]" s!"BT 72 720 Td {lit} Tj ET" (resources := "")
    let bytes := (String.ofList (List.replicate n 'l')).toUTF8
    let ts : Content.TextState :=
      { font := some { name := Name.ofString "F1", size := Content.Fixed.ofInt 1 } }
    prep (doc, bytes) fun (doc, bytes) =>
      let glyphs := match Api.openBytes doc {} with
        | .ok d => match Api.pageText d 0 with
          | .ok t => some t.glyphs.size
          | .error _ => none
        | .error _ => none
      let adv := Text.advanceFn (Text.KeyTable.ofList []) ts bytes
      let txt := Api.textStringOf bytes
      let printed := Print.printObj (.string bytes)
      let json := SafePdf.Shell.Views.Objects.jsonValue (.string bytes)
      (glyphs == some 0 && adv.raw > 0 && txt.length == n &&
          printed.length == 2 * n + 2 && json.length == 2 * n + 4,
        txt.length + printed.length + json.length + adv.raw.toNat % 1000)


/-! ## Probe added by 13.69

**`/ActualText` and CMap splitting.** 13.67c left two readers of a string payload as a byte
list: the `/ActualText` of marked content (`Interp.actualTextOf`, the `actualTextBegin` item,
and text extraction's `actualChars`, a recursion per UTF-16 unit) and the splitting of a shown
string by a CMap (`CMap.codes` of the byte list, in `Text.advanceFn` and
`SplitKind.codesOf`). The item now carries the payload, text extraction decodes it through a
cursor one character per glyph (`Text.shownItems_eq_impl`), and a CMap splits the array
(`Font.CMap.CMap.codesOf_eq_impl`, `Text.advCMap_eq`). A 64 MiB literal `/ActualText`: `ops`
1,822,304 KB before, `text` 4,939,824 KB and 21.6 s before; a 64 MiB UTF-16BE `/ActualText` aborted
`text` with a stack overflow (see `docs/string-payloads.md`, "Done in 13.69", for the figures
after).

The probe: a page with an `n`-byte literal `/ActualText` and an `n`-byte UTF-16BE hex
`/ActualText` in `BDC` property lists and no glyph (`Api.pageText`), the codes of an `n`-byte
string under a two-byte embedded CMap (`SplitKind.codesOf`, `n/2` codes) and its advance
(`Text.advanceFn`, no codes built). -/

/-- The probe of task 13.69: long `/ActualText` payloads and a long string split by a CMap. -/
def actualTextCMapP : Probe where
  name := "actualtext-cmap-payload"
  entry := "Api.pageText, Text.SplitKind.codesOf, Text.advanceFn"
  n0 := 100000
  maxN := 8000000
  setup n :=
    let lit := "(" ++ String.ofList (List.replicate n 'l') ++ ")"
    let hex := "<FEFF" ++ String.join (List.replicate (n / 2) "0041") ++ ">"
    let doc := page1 "[0 0 612 792]"
      s!"/Span << /ActualText {lit} >> BDC EMC /Span << /ActualText {hex} >> BDC EMC"
      (resources := "")
    let bytes := (String.ofList (List.replicate n 'l')).toUTF8
    let m := Font.CMap.parse "1 begincodespacerange <0000> <FFFF> endcodespacerange".toUTF8
    let f : Content.FontRef := { name := Name.ofString "F1", size := Content.Fixed.ofInt 1 }
    let fi : Text.FontInfo :=
      { Text.FontInfo.unknown with split := .cmap m, width := fun _ => Content.Fixed.one }
    let fonts := Text.KeyTable.ofList [(Text.fontKey f, fi)]
    let ts : Content.TextState := { font := some f }
    prep (doc, bytes) fun (doc, bytes) =>
      let glyphs := match Api.openBytes doc {} with
        | .ok d => match Api.pageText d 0 with
          | .ok t => some (t.glyphs.size + t.core.shown.length)
          | .error _ => none
        | .error _ => none
      let codes := (Text.SplitKind.cmap m).codesOf bytes
      let adv := Text.advanceFn fonts ts bytes
      (glyphs == some 0 && codes.length == n / 2 && adv.raw > 0,
        codes.length + adv.raw.toNat % 1000)


/-- Every probe. -/
def probes : List Probe :=
  baseline ++ newProbes ++ probes1333 ++ [saveMarksP, cmapEntriesP, unterminatedP,
    cmapDuplicatesP, cmapSectionsP, storeLoadP, badRunsP, failedHeadersP, marksPageP] ++ probes1356 ++ [patternCellP,
    longNumberP] ++ probes1358 ++ [writeMarksObjStmP, longTokensP] ++ [saveMarksPagesP, longStringP,
    saveLongTextP, shownStringP, actualTextCMapP]

/-- Runs the suite: the number of failing probes. -/
def run : IO Nat := do
  let mut f := 0
  IO.println s!"  scaling: t(2n) <= {ratioMax} x t(n), min of 3 runs, n calibrated to t(n) >= {floorMs} ms"
  for p in probes do
    f := f + (← runProbe p)
  return f

end SafePdf.Tests.Scaling
