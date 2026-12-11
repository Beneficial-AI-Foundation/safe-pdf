import SafePdf.Api
import SafePdf.Shell.Worker.Client
import SafePdf.Shell.Worker.Serve
import Tests.OptionalContent
import Tests.Attachments
import Tests.OpenSettings
import SafePdf.Shell.Views.Signatures

/-!
# Document worker, end to end (tasks 12.2a, 12.2d)

Plan.md §6 Phase 12, "Restricted, stoppable document worker". Spawns the real `worker`
executable (`.lake/build/bin/worker`, a default build target) through
`SafePdf.Shell.Worker.Client` and checks:

* **End to end**: open `Tests/golden/text/latin.pdf` from its bytes; page count; page info;
  render page 1 and compare with the in-process render (`Core.Raster.Glyph.renderDocPage`
  with the same substitute fonts, `Worker.workerFonts`) **byte for byte**; the text of page 1
  equals the in-process `Core.Text.extractDocPage` (and the glyph count, and
  `Api.pageText` with annotations); outline and links of `Tests/golden/pages/outline.pdf`
  equal `Api.outline`; strict mode refuses a file that needs repair; requests before any
  open get `noDocument`; a bad page index and a bad rotation get `pageFailed`.
* **JPX stencil polarity**: the worker opens three PDFs in strict mode. JP2 image
  XObjects, inline JP2 images and their unfiltered control must paint the same six bands.
* **JPX DeviceN tints**: an XObject and an inline image use the same indirect tint
  function and must both paint white and red.
* **Malformed frames** (tag 0, unknown tag, truncated field, trailing byte, zero
  denominator): each gets an `error .malformed` response and the worker keeps serving.
* **Oversized message**: a header above `requestCap` gets `error .tooLong` before any payload
  byte is sent, and the worker exits; a request above the cap is refused by the client
  without sending (`notEncodable`).
* **Kill mid-render**: a render at zoom 8 with a 20 ms timeout is killed (`timeout`), the
  process is gone, and a fresh worker opens and renders the next file.
* **Overhead**: page 1 at zoom 1 rendered 5 times in-process and through the worker (the
  worker's time includes the frame copy and pipe transfer); printed, not asserted.
* **Task 12.2d, the viewer's text and links**: for every page (at most 6) of eight golden files
  and of the optional-content fixture under three layers states, the worker's `pageIndex`
  answer equals the viewer's in-process index (`Select.PageIndex.ofText` of
  `Annot.extractDocPageAnnots`) cell for cell — text, separator, box, line, line directions,
  hidden flags — and the index the viewer rebuilds from it has the same text (byte for byte)
  and search text; `viewLinks` equals `Links.pageLinks`. Layered renders equal the in-process
  render under the same state, and differ between states; hidden text follows the state.
* **Startup flags**: `--no-subst` renders as in process without substitute fonts; a font search
  naming missing directories renders as the default; `--limits` reaches the worker; an unknown
  flag ends the worker with status 5.
* **Task 12.3, resource fences** (`--mem-limit-mib=`, `--cpu-limit-s=`, `Op.selfFence`): a
  worker with a 64 MiB ceiling asked for a ~124 MB render is ended (the watchdog: status 6;
  on Linux possibly an allocation failure under the rlimit backstop) instead of answering, while one with the
  viewer's ceiling renders the same page; a worker with a 1 s CPU fence that busy-loops 4 s
  before a render (`--test-spin-ms`) is ended by `SIGXCPU` before the loop ends, while four
  requests of 0.6 s each (2.4 s in all) are answered: the fence is per request. Task 12.c1:
  the 64 MiB case, and every fence check that fails, is run once more with the worker's
  stderr piped (`diagnose`) and its lines printed (`worker stderr: …`): the fences installed
  and the step that ended it.
* **Task 13.4d, partial pages**: a page of 600 full-page fills spends the default render work
  allowance; the worker answers with an `image` of the pixels painted so far (equal to the
  in-process `renderDocPagePartial`) and `complete = false`; a normal page, and the same page
  under a larger allowance, answer `complete = true`; a tiny allowance (passed with `--limits`)
  stops the fills page; the flag round-trips through the framing, a corrupted flag byte, a cut frame
  and an oversized frame are refused (`partialPage`).
* **Task 13.13a, document facts and attachments** (`factsAttachments`): on golden files, the
  attachments, open-settings and layers fixtures, a file with marks saved by `Save.build`, a
  labelled file with rotations and CropBox origins, encrypted, signed and certified files and the
  13.5 long-structure files (`page-tree-kids.pdf`: 30,000 pages in one answer, its size printed
  and checked against `responseCap`; `flat-outline.pdf`, `wide-dict.pdf`, …), the worker's
  `docFacts` answer equals the in-process calls field for field (pages, open settings, layers,
  attachments list, protection, saved-marks scan, marks), the wire forms convert back to the core
  values, and the answer equals `Serve.answer`'s; every kind of fact is non-empty in some case.
  `attachment i` equals `Attachments.decode` byte for byte (or its error text), out of range is
  `pageFailed`. Malformed facts and attachment frames are `malformed` and the worker keeps
  serving; the client refuses a facts frame above the cap, a cut one and a corrupted one; a
  worker whose facts exceed its response cap (`maxPageSide` 0: 1 MiB; 3,000 labels of 500 bytes)
  answers `responseTooLarge` and keeps serving. Since task 13.59 the pages carry their
  `/Annots` count, compared with the writer's own count (`Write.Annots.editCount` of an empty
  edit) on every case, including a page of 4,090 other programs' annotations, a page whose
  `/Annots` is an indirect array, the same host with marks of ours saved into it, and
  `objstm-annots.pdf` (a page above the 4,096 cap: counted in full).
* **Task 13.59, the cap counts other programs' annotations at add time** (`foreignCap`): on a
  page holding 4,090 annotations of another program, the facts from the worker give 4,090
  others; the viewers' pure add-time check (`Marks.Store.capCheck` with `DocFacts.othersOn`, what
  `Viewer.capCheck` and `FfiMarks.added` call) accepts six highlights and refuses the seventh with
  `Marks.capRefusal`, and `Save.build` (the writer's `capProblem`) agrees: six are saved, seven
  refused with `capText 0 4097`. The same on a host of 4,088 others with a highlight and its
  comment of ours already saved (four elements of ours: its popup counts, our entries are not
  counted as others).
* **Task 13.13b, save, strict check and preview** (`saveCheckPreview`): on golden files, write
  fixtures, the encrypted fixtures and the signed one (fixed 64-byte IV seed), a file with saved
  marks (recoloured, deleted, unchanged) and `objstm-annots.pdf` (a page over the 4,096-annotation
  cap: refused with `Save.build`'s message, since task 13.42 its cap check's `capText`), `saveBuild`'s update equals `Save.build`'s output
  minus the original bytes, `bytes ++ update` equals that output, the ids are the plan's, a
  refusal is `Save.build`'s message, and the answer equals `Serve.answer`'s; a fresh worker with
  no document (`strictCheck`) checks `bytes ++ update` and gives `Save.build`'s marks read back;
  its refusals (a file that needs repair, the original without its update, a deleted mark still
  present, a cut file, `objstm-annots.pdf`'s unchecked output) equal `Save.checkOutput`'s. The
  IV seed is the request's (same seed same AES update, another seed another one; an encrypted
  file with a seed under 32 bytes is refused; an unencrypted one needs none). `preview` equals
  `Save.preview` (`bytes ++ update`, or none). Malformed save frames are `malformed` and the
  worker keeps serving; the client refuses an update frame above the cap, a cut or corrupted
  one, and a strict check above `requestCap`; a header above the cap is `tooLong` and the worker
  exits.
* **Task 14.9, signature verification** (`signatures`): on the verdict fixtures
  (`Tests/fixtures-sig-verify/`, with their root, another root, none and both), four golden matrix
  files (`Tests/golden/sig/`) and sixteen adversarial files (`Tests/adversarial/sig-*`), the
  worker's `verifySigs` answer equals the in-process `Api.verifySignatures` projected by
  `WireVerdict.ofVerdict`, field for field (and `Serve.answer`'s); the summary, headline, notes,
  field name and trailer texts of the wire form are the core's; `sig-isa-no-xref.pdf` and
  `sig-br-trailing-junk.pdf` (no strict open) answer "not verified"; every summary kind, trailer
  changes, unshown bytes, change lists, warnings, signer names, chain paths, claimed signing
  times, flaw details and `/M` occur. Anchors beyond the limits are refused by the worker and by
  `Session.verifySigs` (which otherwise gives the same verdicts and "not verified"); malformed
  `verifySigs` frames are `malformed` and the worker keeps serving; the client refuses a verdict
  frame above the cap, a cut one and a corrupted one; a header above the cap is `tooLong` and the
  worker exits.
-/

namespace SafePdf.Tests.Worker

open SafePdf SafePdf.Core
open SafePdf.Shell.Worker
open SafePdf.Shell.Worker.Protocol (Request Response ErrorKind)

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL worker: {what}"
  return 1

/-- The worker executable (absolute: the worker runs with `/` as working directory). -/
def workerExe : IO (Option System.FilePath) := do
  let p : System.FilePath := ".lake/build/bin/worker"
  if ← p.pathExists then return some (← IO.FS.realPath p) else return none

/-- A short description of a response, for failure messages. -/
def describe : Except ClientError Response → String
  | .error e => s!"client error {e}"
  | .ok (.error k m) => s!"error {reprStr k}: {m}"
  | .ok (.docInfo n r e) => s!"docInfo {n} {r} {e}"
  | .ok (.image w h d c) => s!"image {w}x{h} ({d.size} bytes, complete {c})"
  | .ok (.text s gs) => s!"text {s.length} chars, {gs.length} glyphs"
  | .ok _ => "other response"

/-- `true` iff the response is an error of kind `k`. -/
def isErr (k : ErrorKind) : Except ClientError Response → Bool
  | .ok (.error k' _) => k' == k
  | _ => false

/-- `true` iff the response is `docInfo` with `n` pages. -/
def isDoc (n : Nat) : Except ClientError Response → Bool
  | .ok (.docInfo n' _ _) => n' == n
  | _ => false

/-- Milliseconds since an arbitrary origin. -/
def nowMs : IO Nat := IO.monoMsNow

/-- A PDF that opens only through the repair path (no xref table). -/
def needsRepair : ByteArray :=
  ("%PDF-1.4\n1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n" ++
    "2 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\ntrailer\n<< /Root 1 0 R >>\n%%EOF\n").toUTF8

private def checkImageBands (c : Client) (fixture : String) (bands : Array ByteArray) : IO Nat := do
  let bytes ← IO.FS.readBinFile s!"Tests/golden/jpx/{fixture}.pdf"
  let opened ← c.request (.openDoc bytes false)
  unless isDoc 1 opened do return ← check s!"{fixture} open ({describe opened})" false
  let rendered ← c.request (.render 0 1 0 none)
  let .ok (.image width 8 pixels _) := rendered
    | return ← check s!"{fixture} render ({describe rendered})" false
  let mut row := ByteArray.empty
  for colour in bands do
    for _ in [0:8] do row := row ++ colour
  let mut expected := ByteArray.empty
  for _ in [0:8] do expected := expected ++ row
  check s!"{fixture} expected eight-pixel colour bands" (width == bands.size * 8 && pixels == expected)

/-- End-to-end checks against the in-process API. -/
def endToEnd (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let bytes ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let limits := Limits.default
  let c ← spawn exe
  -- Before any open.
  f := f + (← check "info before open is noDocument" (isErr .noDocument (← c.request .info)))
  -- Open from bytes.
  let some d := (Api.openBytes bytes).toOption | check "latin.pdf opens in process" false
  let r ← c.request (.openDoc bytes true)
  f := f + (← check s!"openDoc → docInfo {d.pageCount} ({describe r})" (isDoc d.pageCount r))
  f := f + (← check "info → docInfo" (isDoc d.pageCount (← c.request .info)))
  -- Page info.
  match ← c.request (.pageInfo 0), Api.pageInfo d 0 with
  | .ok (.pageInfo lbl w h rot), .ok pi =>
    f := f + (← check "pageInfo matches Api.pageInfo"
      (lbl == pi.label && w == pi.size.1 && h == pi.size.2 && rot == rotationToNat pi.rotation))
  | r, _ => f := f + (← check s!"pageInfo ({describe r})" false)
  -- Render page 1, byte for byte against the in-process render.
  let subst ← workerFonts limits
  let some page := d.doc.pages[0]? | check "page 0 exists" false
  let local_ := (Raster.Glyph.renderDocPage limits d.doc page (3 / 2) .r0
    (Filter.Budget.init limits) (subst := subst)).1
  match ← c.request (.render 0 (3 / 2) 0 none), local_ with
  | .ok (.image w h data _), .ok img =>
    f := f + (← check s!"render size {w}x{h} vs {img.w}x{img.h}" (w == img.w && h == img.h))
    f := f + (← check "render bytes equal the in-process render" (data == img.data))
    -- Without substitute fonts (e.g. CI without fonts-urw-base35 in the worker's font
    -- directories) the page's non-embedded text paints nothing on both paths.
    if subst.faces.isEmpty then
      IO.println "  worker: no substitute fonts found; ink check skipped (renders still byte-equal)"
    else
      f := f + (← check "render has ink" (data.toList.any (· < 128)))
  | r, _ => f := f + (← check s!"render ({describe r})" false)
  -- Rotated render too.
  let localR := (Raster.Glyph.renderDocPage limits d.doc page 1 .r90
    (Filter.Budget.init limits) (subst := subst)).1
  match ← c.request (.render 0 1 1 none), localR with
  | .ok (.image w h data _), .ok img =>
    f := f + (← check "rotated render equals the in-process render"
      (w == img.w && h == img.h && data == img.data))
  | r, _ => f := f + (← check s!"rotated render ({describe r})" false)
  -- Text of page 1 against Core.Text.extractDocPage.
  let localT := (Text.extractDocPage limits d.doc page (Filter.Budget.init limits)).1
  match ← c.request (.text 0 false), localT with
  | .ok (.text s gs), .ok pt =>
    f := f + (← check s!"text equals extractDocPage ({s.length} chars)" (s == pt.text && !s.isEmpty))
    f := f + (← check "glyph count equals extractDocPage" (gs.length == pt.glyphs.length))
    let firstOk := match gs.head?, (Api.pageText d 0 { withAnnots := false }).toOption with
      | some g, some t => t.glyphs[0]?.map (fun a => a.origin == g.origin && a.box == g.box &&
          a.text == g.text) == some true
      | _, _ => false
    f := f + (← check "first glyph equals Api.pageText's" firstOk)
  | r, _ => f := f + (← check s!"text ({describe r})" false)
  match ← c.request (.text 0 true), Api.pageText d 0 with
  | .ok (.text s _), .ok t => f := f + (← check "text with annotations equals Api.pageText" (s == t.text))
  | r, _ => f := f + (← check s!"text with annotations ({describe r})" false)
  -- Bad page, bad rotation, bad zoom.
  f := f + (← check "page out of range is pageFailed" (isErr .pageFailed (← c.request (.render 99 1 0 none))))
  f := f + (← check "rotation 4 is pageFailed" (isErr .pageFailed (← c.request (.render 0 1 4 none))))
  f := f + (← check "zoom 0 is pageFailed" (isErr .pageFailed (← c.request (.render 0 0 0 none))))
  f := f + (← check "zoom -1 is pageFailed" (isErr .pageFailed (← c.request (.render 0 (-1) 0 none))))
  -- Outline and links of another document, in the same worker.
  let ob ← IO.FS.readBinFile "Tests/golden/pages/outline.pdf"
  let some od := (Api.openBytes ob).toOption | check "outline.pdf opens in process" false
  f := f + (← check "second openDoc replaces the document" (isDoc od.pageCount (← c.request (.openDoc ob true))))
  match ← c.request .outline with
  | .ok (.outline items) =>
    let expect := Api.outline od
    f := f + (← check s!"outline has {expect.length} items" (items.length == expect.length && !items.isEmpty))
    f := f + (← check "outline titles and depths equal Api.outline"
      (items.map (fun i => (i.title, i.depth)) == expect.map (fun i => (i.title, i.depth))))
    f := f + (← check "outline targets equal Api.outline"
      (items.map (·.target) == expect.map (fun i => Serve.target i.target)))
  | r => f := f + (← check s!"outline ({describe r})" false)
  match ← c.request (.links 0), Api.pageLinks od 0 with
  | .ok (.links ls), .ok expect =>
    f := f + (← check "links equal Api.pageLinks"
      (ls == expect.map fun l => { rect := l.rect, target := Serve.target l.target }))
  | r, _ => f := f + (← check s!"links ({describe r})" false)
  let black := ByteArray.mk #[0, 0, 0, 255]
  let white := ByteArray.mk #[255, 255, 255, 255]
  let red := ByteArray.mk #[255, 0, 0, 255]
  for fixture in ["plain-polarity", "polarity", "inline-polarity"] do
    f := f + (← checkImageBands c fixture #[black, white, red, white, white, red])
  f := f + (← checkImageBands c "named-tints" #[white, red, white, red])
  -- Strict mode.
  f := f + (← check "strict open of a damaged file is openFailed"
    (isErr .openFailed (← c.request (.openDoc needsRepair false))))
  f := f + (← check "after a failed open there is no document" (isErr .noDocument (← c.request .info)))
  match ← c.request (.openDoc needsRepair true) with
  | .ok (.docInfo 0 true _) => pure ()
  | r => f := f + (← check s!"lenient open of a damaged file is repaired ({describe r})" false)
  -- Quit.
  match ← c.request .quit (some 5000) with
  | .ok .bye => pure ()
  | r => f := f + (← check s!"quit → bye ({describe r})" false)
  let code ← c.waitExit
  f := f + (← check s!"worker exits 0 after quit (got {code})" (code == some 0))
  return f

/-- Malformed and oversized frames. -/
def malformed (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let c ← spawn exe
  let payloads : List (String × ByteArray) :=
    [("tag 0", ⟨#[0]⟩), ("unknown tag", ⟨#[200]⟩), ("truncated field", ⟨#[3]⟩),
     ("trailing byte", ⟨#[2, 0]⟩), ("zero denominator", ⟨#[4, 0, 2, 0]⟩),
     ("empty payload", .empty), ("over-long number", ⟨#[3] ++ (List.replicate 30 (0x80 : UInt8)).toArray⟩)]
  for (what, p) in payloads do
    discard <| c.sendRaw (Protocol.header p.size ++ p)
    let r ← c.awaitResponse (some 5000)
    f := f + (← check s!"{what} → malformed ({describe r})" (isErr .malformed r))
  -- Still serving.
  f := f + (← check "still serving after malformed frames" (isErr .noDocument (← c.request .info (some 5000))))
  -- A request above the cap is refused by the client, nothing sent.
  let tiny : Limits := { maxInputBytes := 10 }
  let c' : Client := { c with limits := tiny }
  match ← c'.request (.openDoc (ByteArray.mk (Array.replicate 100 0)) true) with
  | .error .notEncodable => pure ()
  | r => f := f + (← check s!"client refuses a request above requestCap ({describe r})" false)
  f := f + (← check "still serving after a refused request" (isErr .noDocument (← c.request .info (some 5000))))
  -- An oversized header: tooLong, then the worker exits (status 2).
  discard <| c.sendRaw (Protocol.header (2 ^ 32 - 1))
  let r ← c.awaitResponse (some 5000)
  f := f + (← check s!"oversized header → tooLong ({describe r})" (isErr .tooLong r))
  let code ← c.waitExit
  f := f + (← check s!"worker exits 2 after an oversized header (got {code})" (code == some 2))
  -- The protocol's own cap check, without a process.
  f := f + (← check "requestCap fits a 4-byte header" (Protocol.requestCap {} < 2 ^ 32))
  return f

/-- Kill mid-render, then a fresh worker works. -/
def killAndRestart (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let bytes ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let c ← spawn exe
  f := f + (← check "open before kill" (isDoc 1 (← c.request (.openDoc bytes true) (some 10000))))
  let t0 ← nowMs
  let r ← c.request (.render 0 8 0 none) (some 20)
  let t1 ← nowMs
  f := f + (← check s!"render at zoom 8 times out after 20 ms ({describe r})"
    (match r with | .error .timeout => true | _ => false))
  f := f + (← check s!"timeout returns promptly ({t1 - t0} ms)" (t1 - t0 < 2000))
  let st ← c.exited?
  f := f + (← check s!"killed worker is gone ({st})" st.isSome)
  -- The next file, in a fresh worker.
  let ob ← IO.FS.readBinFile "Tests/golden/pages/outline.pdf"
  let c2 ← spawn exe
  match ← c2.request (.openDoc ob true) (some 10000) with
  | .ok (.docInfo n _ _) =>
    f := f + (← check "a fresh worker opens the next file" (n > 0))
    match ← c2.request (.render 0 1 0 none) (some 10000) with
    | .ok (.image w h d _) => f := f + (← check "a fresh worker renders" (d.size == 4 * w * h && w > 0))
    | r => f := f + (← check s!"fresh render ({describe r})" false)
  | r => f := f + (← check s!"fresh open ({describe r})" false)
  c2.close
  return f

/-- Rendering overhead of the worker against in-process rendering (printed). -/
def overhead (exe : System.FilePath) : IO Nat := do
  let bytes ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let limits := Limits.default
  let some d := (Api.openBytes bytes).toOption | check "overhead: open" false
  let some page := d.doc.pages[0]? | check "overhead: page" false
  let subst ← workerFonts limits
  let n := 5
  let t0 ← IO.monoNanosNow
  let mut sz := 0
  for _ in [0:n] do
    match (Raster.Glyph.renderDocPage limits d.doc page 1 .r0 (Filter.Budget.init limits)
        (subst := subst)).1 with
    | .ok img => sz := sz + img.data.size
    | .error _ => pure ()
  let t1 ← IO.monoNanosNow
  let s0 ← IO.monoNanosNow
  let c ← spawn exe
  discard <| c.request (.openDoc bytes true)
  let s1 ← IO.monoNanosNow
  let mut wsz := 0
  for _ in [0:n] do
    match ← c.request (.render 0 1 0 none) with
    | .ok (.image _ _ data _) => wsz := wsz + data.size
    | _ => pure ()
  let t2 ← IO.monoNanosNow
  c.close
  let ms (a b : Nat) : String := s!"{(b - a) / 100000 / 10}.{(b - a) / 100000 % 10}"
  IO.println s!"  worker overhead: {n} renders of page 1 at zoom 1 ({sz / n} bytes each): \
    in-process {ms t0 t1} ms, worker {ms s1 t2} ms; spawn + open {ms s0 s1} ms"
  check "overhead: same image sizes" (sz == wsz)

/-! ## Task 12.2d: the viewer's text index, links, layered renders, startup flags -/

/-- The viewer's in-process text index of a page (`App.Viewer.pageIndex` without a worker):
`Select.PageIndex.ofText` of `Annot.extractDocPageAnnots` under `oc`. -/
def localIndex (limits : Limits) (d : Api.Document) (page : Doc.Page)
    (oc : Option Doc.OptionalContent.State) : Except String Shell.App.Select.PageIndex :=
  match (Annot.extractDocPageAnnots limits d.doc page (Filter.Budget.init limits) (oc := oc)).1 with
  | .ok pt => .ok (Shell.App.Select.PageIndex.ofText pt)
  | .error e => .error (Shell.renderError e)

/-- Whether the worker's `pageIndex` answer is the in-process index, field for field, and the
index rebuilt from it (as the viewer does) has the same text and normalised search text. -/
def sameIndex (ix : Shell.App.Select.PageIndex) (cs : List Protocol.Cell) (ds : List Nat)
    (hs : List Bool) : Bool :=
  let cells := (cs.map fun c =>
    ({ text := c.text, sep := c.sep, box := c.box, line := c.line } : Shell.App.Select.Cell)).toArray
  ix.cells.toList.map (fun c => (c.text, c.sep, c.box, c.line)) ==
      cs.map (fun c => (c.text, c.sep, c.box, c.line)) &&
    ix.lineDirs.toList == ds && ix.hidden.toList == hs &&
    (Shell.App.Select.fullText cells).toUTF8 == (Shell.App.Select.fullText ix.cells).toUTF8 &&
    Shell.App.Select.normChars cells == ix.hay

/-- The text index and the links of every page (at most 6) of `bytes` through the worker `c`
against the in-process ones, under `oc`. Returns failures and the number of non-empty
indexes. -/
def compareDoc (c : Client) (name : String) (bytes : ByteArray)
    (oc : Option Doc.OptionalContent.State := none) : IO (Nat × Nat) := do
  let limits := Limits.default
  let some d := (Api.openBytes bytes).toOption
    | return (← check s!"{name} opens in process" false, 0)
  let mut f := 0
  let mut nonEmpty := 0
  f := f + (← check s!"{name}: openDoc" (isDoc d.pageCount (← c.request (.openDoc bytes true))))
  for i in [0:min d.pageCount 6] do
    let some page := d.doc.pages[i]? | continue
    match ← c.request (.pageIndex i oc), localIndex limits d page oc with
    | .ok (.pageIndex cs ds hs), .ok ix =>
      if !cs.isEmpty then nonEmpty := nonEmpty + 1
      f := f + (← check s!"{name} p{i + 1}: text index equals the in-process index \
        ({cs.length} cells)" (sameIndex ix cs ds hs))
    | .ok (.error _ m), .error m' =>
      f := f + (← check s!"{name} p{i + 1}: same text error ({m} / {m'})" (m == m'))
    | r, _ => f := f + (← check s!"{name} p{i + 1}: pageIndex ({describe r})" false)
    let expect := (Shell.App.Links.pageLinks d.doc limits i).toList.map fun l =>
      ({ box := l.box, action := Serve.action l.action } : Protocol.ViewLink)
    match ← c.request (.viewLinks i) with
    | .ok (.viewLinks ls) =>
      f := f + (← check s!"{name} p{i + 1}: links equal Links.pageLinks ({ls.length})" (ls == expect))
    | r => f := f + (← check s!"{name} p{i + 1}: viewLinks ({describe r})" false)
  return (f, nonEmpty)

/-- Text index and links on golden files, a layered page (render and text under three layers
states), and the timings of a text request. -/
def textLinksLayers (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let limits := Limits.default
  let c ← spawn exe
  let files := ["Tests/golden/text/latin.pdf", "Tests/golden/text/offpage.pdf",
    "Tests/golden/text/lineseps.pdf", "Tests/golden/text/actualtext.pdf",
    "Tests/golden/text/unicode.pdf", "Tests/golden/pages/outline.pdf",
    "Tests/golden/pages/tree.pdf", "Tests/golden/svg/shapes.pdf"]
  let mut nonEmpty := 0
  let mut links := 0
  for file in files do
    let bytes ← IO.FS.readBinFile file
    let (g, n) ← compareDoc c file bytes
    f := f + g
    nonEmpty := nonEmpty + n
    if let some d := (Api.openBytes bytes).toOption then
      links := links + (List.range (min d.pageCount 6)).foldl
        (fun a i => a + (Shell.App.Links.pageLinks d.doc limits i).size) 0
  f := f + (← check s!"some golden pages have text ({nonEmpty})" (nonEmpty ≥ 5))
  f := f + (← check s!"some golden pages have links ({links})" (links ≥ 1))
  -- The layers fixture of the optional-content suite, under the document's default (group 6
  -- OFF), every group ON and group 5 OFF.
  let ocBytes := OptionalContent.fixture
    "<< /OCGs [5 0 R 6 0 R] /D << /Name (Default) /OFF [6 0 R] >> >>"
  let allOn : Doc.OptionalContent.State := { known := [(5, 0), (6, 0)], off := [] }
  let fiveOff : Doc.OptionalContent.State := { known := [(5, 0), (6, 0)], off := [(5, 0)] }
  let states : List (Option Doc.OptionalContent.State) := [none, some allOn, some fiveOff]
  for oc in states do
    let (g, _) ← compareDoc c s!"layers {reprStr oc}" ocBytes oc
    f := f + g
  let some od := (Api.openBytes ocBytes).toOption
    | return f + (← check "layers fixture opens" false)
  let some page := od.doc.pages[0]? | return f + (← check "layers page" false)
  discard <| c.request (.openDoc ocBytes true)
  let subst ← workerFonts limits
  let mut imgs : List ByteArray := []
  for oc in states do
    let here := (Raster.Glyph.renderDocPage limits od.doc page 1 .r0 (Filter.Budget.init limits)
      (subst := subst) (oc := oc)).1
    match ← c.request (.render 0 1 0 oc), here with
    | .ok (.image w h data _), .ok img =>
      f := f + (← check s!"layered render {reprStr oc} equals the in-process render"
        (w == img.w && h == img.h && data == img.data))
      imgs := imgs ++ [data]
    | r, _ => f := f + (← check s!"layered render {reprStr oc} ({describe r})" false)
  f := f + (← check "the layers states render differently"
    (match imgs with | [a, b, c'] => a != b && b != c' | _ => false))
  -- Hidden text follows the layers state.
  let has (cs : List Protocol.Cell) : Bool :=
    ((String.join (cs.map (·.text))).splitOn "HIDDENTEXT").length > 1
  match ← c.request (.pageIndex 0 none), ← c.request (.pageIndex 0 (some allOn)) with
  | .ok (.pageIndex a _ _), .ok (.pageIndex b _ _) =>
    f := f + (← check "text hidden by the default layers state is not in the index, \
      and is with every group ON" (!has a && has b))
  | _, _ => f := f + (← check "layers text requests" false)
  -- A page out of range.
  f := f + (← check "pageIndex of a page out of range is pageFailed"
    (isErr .pageFailed (← c.request (.pageIndex 99 none))))
  f := f + (← check "viewLinks of a page out of range is pageFailed"
    (isErr .pageFailed (← c.request (.viewLinks 99))))
  -- Timing: the text index of latin.pdf page 1, in process and through the worker.
  let bytes ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let some d := (Api.openBytes bytes).toOption | return f
  let some p0 := d.doc.pages[0]? | return f
  discard <| c.request (.openDoc bytes true)
  let n := 5
  let t0 ← IO.monoNanosNow
  let mut k := 0
  for _ in [0:n] do
    match localIndex limits d p0 none with
    | .ok ix => k := k + ix.cells.size
    | .error _ => pure ()
  let t1 ← IO.monoNanosNow
  for _ in [0:n] do
    match ← c.request (.pageIndex 0 none) with
    | .ok (.pageIndex cs _ _) => k := k + cs.length
    | _ => pure ()
  let t2 ← IO.monoNanosNow
  let ms (a b : Nat) : String := s!"{(b - a) / 100000 / 10}.{(b - a) / 100000 % 10}"
  IO.println s!"  worker text index: {n} × latin.pdf page 1 ({k / (2 * n)} cells): \
    in-process {ms t0 t1} ms, worker {ms t1 t2} ms"
  c.close
  return f

/-- Startup flags: `--no-subst` renders as in process without substitute fonts; a font search
naming missing directories renders as the default; `--limits` reaches the worker; an unknown
flag ends the worker (status 5) before it reads anything. -/
def startupFlags (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let limits := Limits.default
  let bytes ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let some d := (Api.openBytes bytes).toOption | return (← check "latin opens" false)
  let some page := d.doc.pages[0]? | return (← check "latin page" false)
  let renderWith (subst : Raster.Subst.SubstFonts) :=
    (Raster.Glyph.renderDocPage limits d.doc page 1 .r0 (Filter.Budget.init limits)
      (subst := subst)).1
  let subst ← workerFonts limits
  let noFaces ← workerFaces { noSubst := true }
  f := f + (← check "workerFaces with noSubst is empty" noFaces.isEmpty)
  let cases : List (String × Protocol.StartConfig × Raster.Subst.SubstFonts) :=
    [("--no-subst", { noSubst := true }, {}),
     ("--home/--font-dir of missing directories",
       { home := some "/nonexistent-safepdf-home", fontDirs := ["/nonexistent-safepdf-fonts"] },
       subst)]
  for (what, start, sf) in cases do
    let c ← spawn exe limits #[] start
    discard <| c.request (.openDoc bytes true) (some 10000)
    match ← c.request (.render 0 1 0 none) (some 20000), renderWith sf with
    | .ok (.image w h data _), .ok img =>
      f := f + (← check s!"worker started with {what} renders as in process"
        (w == img.w && h == img.h && data == img.data))
      if what == "--no-subst" && !subst.faces.isEmpty then
        match renderWith subst with
        | .ok img2 => f := f + (← check "--no-subst changes the render (substitutes found here)"
            (img2.data != data))
        | .error _ => pure ()
    | r, _ => f := f + (← check s!"render with {what} ({describe r})" false)
    c.close
  -- A changed limit reaches the worker: a page side cap of 10 pixels bounds a zoom-1 render
  -- of the 612 × 792 page.
  let c ← spawn exe { maxPageSide := 10 }
  discard <| c.request (.openDoc bytes true) (some 10000)
  let r ← c.request (.render 0 1 0 none) (some 20000)
  f := f + (← check s!"--limits reaches the worker ({describe r})"
    (match r with | .ok (.image w h _ _) => w ≤ 10 && h ≤ 10 | .ok (.error ..) => true | _ => false))
  c.close
  -- An unknown flag.
  let child ← IO.Process.spawn
    { toStdioConfig := workerStdio, cmd := exe.toString, args := #["--bogus"], cwd := some "/",
      env := #[], inheritEnv := false }
  let cb : Client := { child, limits, status := ← IO.mkRef none }
  let code ← cb.waitExit
  f := f + (← check s!"an unknown flag ends the worker with status 5 (got {code})" (code == some 5))
  return f

/-- Read a stream to its end, discarding the bytes (a render's pixels are not UTF-8). -/
def drain (s : IO.FS.Handle) : IO Unit := do
  repeat
    if (← s.read 65536).isEmpty then break

/-- Task 12.c1 diagnostics for a failed fence check: run the worker again with `start`, send
`reqs` and close its stdin, with **stderr piped** (the client discards it), wait up to
`timeoutMs` (then kill), and print its exit status and every stderr line: its confinement and
fences, or the one line of the step that failed (startup, watchdog, `SIGXCPU`, `SIGABRT`). -/
def diagnose (exe : System.FilePath) (start : Protocol.StartConfig) (reqs : List Request)
    (timeoutMs : Nat := 30000) : IO Unit := do
  let child ← IO.Process.spawn
    { stdin := .piped, stdout := .piped, stderr := .piped, cmd := exe.toString,
      args := start.toArgs, cwd := some "/", env := #[], inheritEnv := false }
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let out ← IO.asTask (drain child.stdout) .dedicated
  let (stdin, child) ← child.takeStdin
  for r in reqs do
    if let some f := Protocol.frameRequest {} r then
      try stdin.write f; stdin.flush catch _ => pure ()
  let deadline := (← nowMs) + timeoutMs
  let mut code := none
  repeat
    if let some s ← (try child.tryWait catch _ => pure none) then
      code := some s
      break
    if (← nowMs) ≥ deadline then
      try child.kill catch _ => pure ()
      code := ← (try some <$> child.wait catch _ => pure none)
      break
    IO.sleep 5
  discard <| IO.wait out
  let err := match ← IO.wait err with | .ok s => s | .error e => s!"(stderr: {e})"
  IO.println s!"    diagnose {start.toArgs.toList.drop 1}: exit {code}"
  for l in err.splitOn "\n" do
    if !l.isEmpty then IO.println s!"    worker stderr: {l}"

/-- Task 12.3: the worker's memory and CPU fences (see the module doc). -/
def fences (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let bytes ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  -- Memory: page 1 (612 × 792) at zoom 8 is 4896 × 6336 pixels, 124 MB of RGBA.
  let small : Protocol.StartConfig := { noSubst := true, memLimitMiB := 64 }
  let c ← spawn exe (start := small)
  let r0 ← c.request (.openDoc bytes true) (some 10000)
  f := f + (← check s!"a 64 MiB worker opens latin.pdf ({describe r0})" (isDoc 1 r0))
  let r ← c.request (.render 0 8 0 none) (some 20000)
  let code ← c.waitExit 5000
  IO.println s!"  worker fences: 64 MiB worker asked for a 124 MB render: {describe r}, exit {code}"
  -- Task 12.c1: always shown (fast: the worker ends at once) — its stderr names the fences
  -- installed and the mechanism that ended it.
  diagnose exe small [.openDoc bytes true, .render 0 8 0 none]
  f := f + (← check s!"the memory ceiling ends the worker instead of answering ({describe r})"
    (match r with | .error (.exited _) => true | _ => false))
  f := f + (← check s!"the ended worker exited with a failure status ({code})"
    (match code with | some k => k != 0 | none => false))
  let big : Protocol.StartConfig := { noSubst := true, memLimitMiB := 2048 }
  let c ← spawn exe (start := big)
  discard <| c.request (.openDoc bytes true) (some 10000)
  let r ← c.request (.render 0 8 0 none) (some 60000)
  let k ← check s!"a 2048 MiB worker renders the same page ({describe r})"
    (match r with | .ok (.image w h _ _) => w == 4896 && h == 6336 | _ => false)
  c.close
  if k > 0 then diagnose exe big [.openDoc bytes true, .render 0 8 0 none, .quit] 60000
  f := f + k
  -- CPU: one request spinning 4 s under a 1 s fence.
  let spin4 : Protocol.StartConfig := { noSubst := true, cpuLimitS := 1, spinMs := 4000 }
  let c ← spawn exe (start := spin4)
  discard <| c.request (.openDoc bytes true) (some 10000)
  let t0 ← nowMs
  let r ← c.request (.render 0 1 0 none) (some 20000)
  let t1 ← nowMs
  let code ← c.waitExit 5000
  IO.println s!"  worker fences: 1 s CPU fence, 4 s spin: {describe r} after {t1 - t0} ms, exit {code}"
  let k ← check s!"the CPU fence ends a 4 s request ({describe r}, {t1 - t0} ms)"
    (match r with | .error (.exited _) => t1 - t0 < 3900 | _ => false)
  let k := k + (← check s!"ended by SIGXCPU or with a failure status ({code})"
    (match code with | some k => k != 0 | none => false))
  if k > 0 then diagnose exe spin4 [.openDoc bytes true, .render 0 1 0 none, .quit] 20000
  f := f + k
  -- Per request: four 0.6 s requests under the same 1 s fence are all answered.
  let spin06 : Protocol.StartConfig := { noSubst := true, cpuLimitS := 1, spinMs := 600 }
  let c ← spawn exe (start := spin06)
  discard <| c.request (.openDoc bytes true) (some 10000)
  let mut answered := 0
  for _ in [0:4] do
    match ← c.request (.render 0 1 0 none) (some 20000) with
    | .ok (.image ..) => answered := answered + 1
    | _ => pure ()
  let k ← check s!"the CPU fence is re-armed per request ({answered}/4 answered)" (answered == 4)
  c.close
  if k > 0 then
    diagnose exe spin06 ([.openDoc bytes true] ++ List.replicate 4 (.render 0 1 0 none) ++ [.quit])
  f := f + k
  return f

/-- A one-page Letter PDF (with an xref table) whose content stream paints `n` full-page
red rectangles: `n` fills of about 0.5 M counted steps each, so enough of them spend the default
render work allowance (62 M steps at 72 dpi) while the page stays a few KiB. -/
def manyFills (n : Nat) : ByteArray :=
  let content := String.join (List.replicate n "1 0 0 rg 0 0 612 792 re f\n")
  let objs : List String :=
    ["<< /Type /Catalog /Pages 2 0 R >>",
     "<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
     "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 4 0 R >>",
     s!"<< /Length {content.utf8ByteSize} >>\nstream\n{content}endstream"]
  let head := "%PDF-1.4\n"
  let (body, offs) := objs.zipIdx.foldl (fun (acc : String × List Nat) (o, i) =>
    (acc.1 ++ s!"{i + 1} 0 obj\n{o}\nendobj\n", acc.2 ++ [acc.1.utf8ByteSize])) (head, [])
  let xref := String.join (offs.map fun o =>
    let t := toString o
    "".pushn '0' (10 - t.length) ++ t ++ " 00000 n \n")
  (body ++ s!"xref\n0 {objs.length + 1}\n0000000000 65535 f \n{xref}" ++
    s!"trailer\n<< /Size {objs.length + 1} /Root 1 0 R >>\nstartxref\n{body.utf8ByteSize}\n%%EOF\n").toUTF8

/-- Task 13.4d: the render work allowance reaches the worker and the stopped-page state comes
back with the image. A page of 600 full-page fills spends the default allowance: the worker
answers with an image (`4 · w · h` bytes, the pixels painted before the stop, equal to the
in-process `renderDocPagePartial`) and `complete = false`; a normal page (`latin.pdf`) answers
`complete = true`; a worker started with a larger allowance completes the stopped page, one with
a tiny allowance stops the fills page (the `Limits` fields travel on the command line; not
`latin.pdf`, whose glyph runs are skipped when no substitute fonts are installed, as in CI). The
response carries the flag through the framing (round trip, a corrupted flag byte is refused, a
cut frame is incomplete, an oversized header is refused); the in-process `Serve.answer` gives the
same answers. -/
def partialPage (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let limits := Limits.default
  let fills := manyFills 600
  let some d := (Api.openBytes fills).toOption | return (← check "many-fill page opens in process" false)
  let some page := d.doc.pages[0]? | return (← check "many-fill page exists" false)
  let subst ← workerFonts limits
  -- In process: the stop reason and the pixels.
  let local_ := (Raster.Glyph.renderDocPagePartial limits d.doc page 1 .r0
    (Filter.Budget.init limits) (subst := subst)).1
  let some pr := local_.toOption | return (← check "many-fill page renders in process" false)
  f := f + (← check "the in-process render of 600 full-page fills is partial" pr.exceeded)
  let c ← spawn exe limits
  let r0 ← c.request (.openDoc fills false) (some 10000)
  f := f + (← check s!"many-fill page opens in the worker ({describe r0})" (isDoc 1 r0))
  let r ← c.request (.render 0 1 0 none) (some 30000)
  match r with
  | .ok (.image w h data complete) =>
    f := f + (← check s!"stopped page: image of {4 * w * h} bytes ({data.size})" (data.size == 4 * w * h && w == 612 && h == 792))
    f := f + (← check "stopped page: complete = false" (!complete))
    f := f + (← check "stopped page: the pixels equal the in-process partial render"
      (w == pr.image.w && h == pr.image.h && data == pr.image.data))
    f := f + (← check "stopped page: the first fills are painted (red)"
      (data.size ≥ 4 && data.get! 0 == 255 && data.get! 1 == 0 && data.get! 2 == 0))
  | _ => f := f + (← check s!"stopped page: render ({describe r})" false)
  -- The worker still serves after a stopped page (it is not an error).
  f := f + (← check "the worker serves after a stopped page" (isDoc 1 (← c.request .info (some 5000))))
  c.close
  -- A larger allowance completes the same page.
  let c ← spawn exe { limits with renderStepFactor := 1000000 }
  discard <| c.request (.openDoc fills false) (some 10000)
  match ← c.request (.render 0 1 0 none) (some 60000) with
  | .ok (.image w h _ complete) =>
    f := f + (← check s!"a larger allowance completes the page ({w}x{h})" complete)
  | r => f := f + (← check s!"larger allowance render ({describe r})" false)
  c.close
  -- A normal page is complete; a tiny allowance stops it.
  let latin ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let c ← spawn exe limits
  discard <| c.request (.openDoc latin true) (some 10000)
  match ← c.request (.render 0 1 0 none) (some 20000) with
  | .ok (.image _ _ _ complete) => f := f + (← check "a normal page is complete" complete)
  | r => f := f + (← check s!"normal page render ({describe r})" false)
  c.close
  -- The tiny-allowance case uses the fills page, not `latin.pdf`: without substitute fonts
  -- (CI) `latin.pdf`'s glyph runs are skipped and its counted work can stay within 1 step.
  let c ← spawn exe { limits with renderStepFactor := 0, renderStepFloor := 1 }
  discard <| c.request (.openDoc fills false) (some 10000)
  match ← c.request (.render 0 1 0 none) (some 20000) with
  | .ok (.image w h data complete) =>
    f := f + (← check "a tiny allowance (--limits) stops the fills page (complete = false, full-size image)"
      (!complete && data.size == 4 * w * h && w > 0))
  | r => f := f + (← check s!"tiny allowance render ({describe r})" false)
  c.close
  -- The in-process answer (the worker loop's pure core) agrees.
  let (st, _) := Serve.answer { subst } (.openDoc fills false) limits
  match (Serve.answer st (.render 0 1 0 none) limits).2 with
  | .image w h data complete =>
    f := f + (← check "Serve.answer: stopped page has complete = false and the same pixels"
      (!complete && w == pr.image.w && h == pr.image.h && data == pr.image.data))
  | _ => f := f + (← check "Serve.answer render" false)
  -- Framing: the flag survives, a corrupted flag byte and a cut frame are refused, an oversized
  -- frame is refused.
  for complete in [true, false] do
    let m : Response := .image 1 1 ⟨#[1, 2, 3, 4]⟩ complete
    match Protocol.decodeFrame Protocol.response (Protocol.responseCap limits)
        (Protocol.encodeFrame Protocol.response m) 0 with
    | .ok m' _ => f := f + (← check s!"image frame round trip (complete = {complete})" (m' == m))
    | _ => f := f + (← check s!"image frame decodes (complete = {complete})" false)
  let enc := Protocol.response.enc (.image 1 1 ⟨#[1, 2, 3, 4]⟩ false)
  let bad := enc.set! (enc.size - 1) 2
  f := f + (← check "a corrupted completeness byte is refused"
    (match Protocol.decodeBody Protocol.response bad with | .error _ => true | .ok _ => false))
  let frame := Protocol.encodeFrame Protocol.response (.image 1 1 ⟨#[1, 2, 3, 4]⟩ false)
  f := f + (← check "a frame cut before the flag byte is incomplete"
    (match Protocol.decodeFrame Protocol.response (Protocol.responseCap limits)
        (frame.extract 0 (frame.size - 1)) 0 with | .incomplete => true | _ => false))
  f := f + (← check "an image frame above the cap is refused"
    (match Protocol.decodeFrame Protocol.response 4 frame 0 with | .error _ => true | _ => false))
  return f

/-! ## Task 13.13a: document facts and attachments -/

/-- A PDF of three pages with page labels, CropBoxes with an origin away from 0 and the four
rotations, and an open action. -/
def labelledPdf : ByteArray :=
  Tests.Attachments.mkPdf
    [Tests.Attachments.T "<< /Type /Catalog /Pages 2 0 R /PageLabels << /Nums [0 << /S /r >> 2 << /S /A /P (App-) /St 3 >>] >> /PageLayout /TwoColumnRight /OpenAction [4 0 R /FitH 500] >>",
     Tests.Attachments.T "<< /Type /Pages /Kids [3 0 R 4 0 R 5 0 R] /Count 3 /MediaBox [0 0 612 792] /Rotate 90 >>",
     Tests.Attachments.T "<< /Type /Page /Parent 2 0 R /CropBox [10.5 -20 300.25 400] >>",
     Tests.Attachments.T "<< /Type /Page /Parent 2 0 R /Rotate 180 /MediaBox [-100 -50 500 700] >>",
     Tests.Attachments.T "<< /Type /Page /Parent 2 0 R /Rotate 270 /CropBox [0 0 1000 50] >>"]

/-- A PDF of `n` pages whose labels carry a prefix of `k` bytes (the label reader keeps 500 of
them: an answer of about `n · min k 500` bytes). -/
def longLabelsPdf (n k : Nat) : ByteArray :=
  let kids := String.intercalate " " ((List.range n).map fun i => s!"{i + 3} 0 R")
  Tests.Attachments.mkPdf
    ([Tests.Attachments.T s!"<< /Type /Catalog /Pages 2 0 R /PageLabels << /Nums [0 << /S /D /P ({String.ofList (List.replicate k 'p')}) >>] >> >>",
      Tests.Attachments.T s!"<< /Type /Pages /Kids [{kids}] /Count {n} /MediaBox [0 0 612 792] >>"] ++
     (List.range n).map fun _ => Tests.Attachments.T "<< /Type /Page /Parent 2 0 R >>")

/-- `bytes` with our marks saved into it by `Save.build` (highlight with a comment, note,
free text, ink), or `none`. -/
def withSavedMarks (bytes : ByteArray) : Option ByteArray := do
  let limits := Limits.default
  let d ← (Api.openBytes bytes).toOption
  let s : Shell.App.Marks.Store := {}
  let (s, _) ← s.addHighlight 0 .green [⟨72, 700, 200, 712⟩]
  let (s, _) := s.addNote 0 .yellow "a comment, grüße" (.quads [⟨72, 700, 200, 712⟩])
  let (s, _) := s.addNote 0 .blue "a note" (.point ⟨300, 500⟩)
  let (s, _) := s.add 0 .yellow (.freeText "free text" ⟨100, 400⟩ 14 (255, 0, 0))
  let (s, _) := s.add 0 .yellow (.ink [[⟨10, 10⟩, ⟨50, 80⟩, ⟨90, 20⟩]] 3 60 (0, 0, 255))
  let (out, _, _) ← (Shell.App.Save.build limits d.doc s "D:20261204120000Z" .empty).toOption
  return out

/-- Task 13.59: a host of two pages: page 1 holds `n` annotations of another program (distinct
`/Square` objects, a direct `/Annots` array), page 2 three references through an indirect
`/Annots` array. -/
def foreignHost (n : Nat) : ByteArray :=
  let refs := " ".intercalate ((List.range n).map fun i => s!"{i + 7} 0 R")
  Tests.Attachments.mkPdf
    ([Tests.Attachments.T "<< /Type /Catalog /Pages 2 0 R >>",
      Tests.Attachments.T "<< /Type /Pages /Kids [3 0 R 4 0 R] /Count 2 /MediaBox [0 0 612 792] >>",
      Tests.Attachments.T s!"<< /Type /Page /Parent 2 0 R /Annots [{refs}] >>",
      Tests.Attachments.T "<< /Type /Page /Parent 2 0 R /Annots 5 0 R >>",
      Tests.Attachments.T "[6 0 R 6 0 R 6 0 R]",
      Tests.Attachments.T "<< /Type /Annot /Subtype /Square /Rect [300 300 320 320] >>"] ++
     (List.range n).map fun i =>
       Tests.Attachments.T s!"<< /Type /Annot /Subtype /Square /Rect [{i % 500} 10 {i % 500 + 5} 15] /NM (other-{i}) >>")

/-- `bytes` with a highlight and its comment of ours saved on page 1 by `Save.build` (two
`/Annots` elements: the highlight and its popup), or `none`. -/
def withSavedComment (bytes : ByteArray) : Option ByteArray := do
  let d ← (Api.openBytes bytes).toOption
  let s : Shell.App.Marks.Store := {}
  let (s, _) ← s.addHighlight 0 .green [⟨72, 700, 200, 712⟩]
  let (s, _) := s.addNote 0 .yellow "ours" (.quads [⟨72, 700, 200, 712⟩])
  let (out, _, _) ← (Shell.App.Save.build Limits.default d.doc s "D:20261205120000Z" .empty).toOption
  return out

/-- The facts in process, with the shells' calls one by one (not through `Serve.factsOf`): what
the worker's answer must equal field for field. -/
def localFacts (limits : Limits) (doc : Doc.Doc) : Protocol.DocFacts :=
  let labels := Shell.App.Links.labels doc limits
  let es := Shell.App.Save.scan doc limits
  { pages := (List.range doc.pages.size).filterMap fun i => doc.pages[i]?.map fun p =>
      ⟨Raster.Geom.Box.ofRect p.cropBox, rotationToNat p.rotate, labels[i]?.getD "",
        (Write.Annots.editCount limits doc { index := i }).getD 0⟩
    openSettings := .ofSettings (Doc.OpenSettings.read doc limits)
    layers := ((Doc.OptionalContent.read (Content.Run.resolve (Text.docSource limits doc)) limits
      (Filter.Budget.init limits) doc.catalog).1).map .ofConfig
    attachments := Doc.Attachments.list doc limits
    protection := Serve.protectionOf (Shell.App.Save.protection doc limits)
    saved := es.map Serve.savedOf
    marks := Shell.App.Save.readMarks doc limits }

/-- Field-by-field comparison of the worker's facts `w` with the in-process facts of `d`;
returns failures. Also checks that the wire forms convert back to the core values the shells
use (open settings, layers configuration, scan entries, protection) and that the pages agree
with `Api.pageInfo` (CropBox, size, rotation) and the macOS geometry (`Box.ofRect` of
`Api.page`'s CropBox). -/
def compareFacts (name : String) (limits : Limits) (d : Api.Document) (w : Protocol.DocFacts) :
    IO Nat := do
  let mut f := 0
  let l := localFacts limits d.doc
  f := f + (← check s!"{name}: facts list {d.pageCount} pages ({w.pages.length})"
    (w.pages.length == d.pageCount))
  f := f + (← check s!"{name}: page facts (CropBox, /Rotate, label, /Annots count) equal in-process"
    (w.pages == l.pages))
  f := f + (← check s!"{name}: /Annots counts equal the writer's count page by page"
    ((List.range w.pages.length).all fun i =>
      (w.pages[i]?.map (·.annots)) ==
        some ((Write.Annots.editCount limits d.doc { index := i }).getD 0)))
  f := f + (← check s!"{name}: others never exceed the /Annots count"
    ((List.range w.pages.length).all fun i =>
      w.othersOn i ≤ (w.pages[i]?.map (·.annots)).getD 0))
  let api := (List.range (min d.pageCount 50)).all fun i =>
    match Api.pageInfo d i, d.page i, w.pages[i]? with
    | .ok pi, .ok p, some pf =>
      pf.rotation == rotationToNat pi.rotation && pf.crop == pi.cropBox &&
        pf.crop == Raster.Geom.Box.ofRect p.cropBox &&
        Raster.Geom.screenSize 1 pi.rotation pf.crop == pi.size
    | _, _, _ => false
  f := f + (← check s!"{name}: page facts agree with Api.pageInfo and Api.page" api)
  f := f + (← check s!"{name}: open settings equal in-process" (w.openSettings == l.openSettings))
  let os := Doc.OpenSettings.read d.doc limits
  f := f + (← check s!"{name}: open settings convert back"
    (Protocol.OpenFacts.ofSettings (w.openSettings.toSettings d.doc.pages.size) == l.openSettings &&
      ((w.openSettings.toSettings d.doc.pages.size).dest.map (·.page)) == os.dest.map (·.page)))
  f := f + (← check s!"{name}: layers configuration equal in-process" (w.layers == l.layers))
  f := f + (← check s!"{name}: layers configuration converts back"
    ((w.layers.map fun x => Protocol.LayersFacts.ofConfig x.toConfig) == l.layers &&
      (w.layers.map fun x => x.toConfig.initial) ==
        (Serve.layersOf limits d.doc).map (·.initial)))
  f := f + (← check s!"{name}: attachments list equal in-process ({w.attachments.entries.length})"
    (w.attachments == l.attachments))
  f := f + (← check s!"{name}: protection equal in-process" (w.protection == l.protection))
  let pr := Shell.App.Save.protection d.doc limits
  f := f + (← check s!"{name}: protection converts back (refusal, notes)"
    (Shell.App.Save.refusal (Serve.toProtection w.protection) == Shell.App.Save.refusal pr &&
      Shell.App.Save.notes (Serve.toProtection w.protection) == Shell.App.Save.notes pr))
  f := f + (← check s!"{name}: saved-marks scan equal in-process ({w.saved.length})"
    (w.saved == l.saved))
  let es := Shell.App.Save.scan d.doc limits
  f := f + (← check s!"{name}: scan entries convert back (refs, popups, dates)"
    (Shell.App.Save.marksOf (w.saved.map Serve.entryOfSaved) == Shell.App.Save.marksOf es &&
      (w.saved.map Serve.entryOfSaved).map (fun e => (e.ref, e.popup, e.created, e.commentId)) ==
        es.map (fun e => (e.ref, e.popup, e.created, e.commentId))))
  f := f + (← check s!"{name}: marks equal Save.readMarks ({w.marks.length})" (w.marks == l.marks))
  return f

/-- Opens `bytes` in process and in the worker `c`, asks for the facts and compares them
(`compareFacts`) and with `Serve.answer`'s; returns failures and the encoded answer's size. -/
def factsCase (c : Client) (name : String) (bytes : ByteArray) (limits : Limits := Limits.default) :
    IO (Nat × Nat) := do
  let some d := (Api.openBytes bytes { limits }).toOption
    | return (← check s!"{name} opens in process" false, 0)
  let r0 ← c.request (.openDoc bytes true) (some 30000)
  unless isDoc d.pageCount r0 do return (← check s!"{name}: openDoc ({describe r0})" false, 0)
  let t0 ← nowMs
  let r ← c.request .docFacts (some 30000)
  let t1 ← nowMs
  match r with
  | .ok (.docFacts w) =>
    let size := (Protocol.response.enc (.docFacts w)).size
    let mut f ← compareFacts name limits d w
    let (st, _) := Serve.answer {} (.openDoc bytes true) limits
    f := f + (← check s!"{name}: the worker's facts equal Serve.answer's"
      ((Serve.answer st .docFacts limits).2 == .docFacts w))
    IO.println s!"  worker facts: {name}: {w.pages.length} pages, {size} bytes, {t1 - t0} ms"
    return (f, size)
  | r => return (← check s!"{name}: docFacts ({describe r})" false, 0)

/-- Task 13.13a: the facts and attachment requests against the in-process results, on golden
files, fixtures of the attachments, open-settings and layers suites, a file with saved marks,
encrypted and signed files and the 13.5 long-structure files (the 30,000-page tree in one
answer); attachments byte for byte; malformed and oversized frames; an answer above the cap is
an error and the worker keeps serving. -/
def factsAttachments (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let limits := Limits.default
  let c ← spawn exe limits
  -- Before any open.
  f := f + (← check "docFacts before open is noDocument" (isErr .noDocument (← c.request .docFacts)))
  f := f + (← check "attachment before open is noDocument"
    (isErr .noDocument (← c.request (.attachment 0))))
  let latin ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let some saved := withSavedMarks latin | return (← check "Save.build writes marks into latin.pdf" false)
  let ocProps := "<< /OCGs [5 0 R 6 0 R] /D << /Name (Default) /OFF [6 0 R] " ++
    "/Order [5 0 R [(Sub) 6 0 R] [6 0 R [5 0 R]]] /RBGroups [[5 0 R 6 0 R]] /Locked [5 0 R] >> >>"
  let mut cases : List (String × ByteArray) :=
    [("latin.pdf", latin), ("latin.pdf with saved marks", saved),
     ("labelled pages", labelledPdf),
     ("attachments fixture", Tests.Attachments.treePdf),
     ("attachments (odd)", Tests.Attachments.oddPdf),
     ("open settings fixture", Tests.OpenSettings.fixture
       "/PageLayout /TwoPageRight /PageMode /UseOC /OpenAction [5 0 R /XYZ 72 700 1.5] /ViewerPreferences << /HideToolbar true /Direction /R2L /NonFullScreenPageMode /UseThumbs >> /PageLabels 99")
     , ("open settings with issues, certified", Tests.OpenSettings.fixture
       "/PageLayout /Diagonal /OpenAction << /S /Launch /F (x) >> /Perms << /DocMDP << /Type /Sig /Reference [<< /TransformMethod /DocMDP /TransformParams << /P 1 >> >>] >> >> /AcroForm << /SigFlags 3 >>")
     , ("layers fixture", Tests.OptionalContent.fixture ocProps)
     , ("4,090 foreign annotations", foreignHost 4090)
     , ("foreign annotations with ours saved", (withSavedComment (foreignHost 4088)).getD .empty)]
  for file in ["Tests/golden/pages/outline.pdf", "Tests/golden/pages/tree.pdf",
      "Tests/golden/text/unicode.pdf",
      "Tests/golden/text/enc-rc4-40.pdf", "Tests/golden/text/enc-aes-256.pdf",
      "Tests/adversarial/encrypted/sig-aesv2.pdf", "Tests/adversarial/encrypted/rc4-v4.pdf",
      "Tests/adversarial/flat-outline.pdf", "Tests/adversarial/wide-dict.pdf",
      "Tests/adversarial/dests-name-tree.pdf", "Tests/adversarial/many-revisions.pdf",
      "Tests/adversarial/objstm-annots.pdf", "Tests/adversarial/page-tree-kids.pdf"] do
    cases := cases ++ [(file, ← IO.FS.readBinFile file)]
  let mut nonEmpty : List String := []
  for (name, bytes) in cases do
    let (g, size) ← factsCase c name bytes
    f := f + g
    if name == "Tests/adversarial/page-tree-kids.pdf" then
      f := f + (← check s!"the 30,000-page tree's facts fit one answer ({size} bytes ≤ {Protocol.responseCap limits})"
        (size > 0 && size ≤ Protocol.responseCap limits))
    -- Which kinds of facts the cases exercise (so that no field is compared only empty).
    if let some d := (Api.openBytes bytes).toOption then
      let l := localFacts limits d.doc
      if l.layers.isSome then nonEmpty := "layers" :: nonEmpty
      if !l.attachments.entries.isEmpty then nonEmpty := "attachments" :: nonEmpty
      if !l.attachments.icons.isEmpty then nonEmpty := "icons" :: nonEmpty
      if !l.saved.isEmpty then nonEmpty := "saved" :: nonEmpty
      if l.saved.any (·.popup.isSome) then nonEmpty := "popups" :: nonEmpty
      if l.openSettings.dest.isSome then nonEmpty := "dest" :: nonEmpty
      if !l.openSettings.issues.isEmpty then nonEmpty := "issues" :: nonEmpty
      if l.protection.methods.isSome then nonEmpty := "encrypted" :: nonEmpty
      if l.protection.sig != .unsigned then nonEmpty := "signed" :: nonEmpty
      if l.pages.any (·.rotation != 0) then nonEmpty := "rotation" :: nonEmpty
      if l.pages.any (fun p => p.crop.llx != 0) then nonEmpty := "origin" :: nonEmpty
      if l.pages.any (fun p => !p.label.isEmpty && p.label.toNat?.isNone) then
        nonEmpty := "labels" :: nonEmpty
      if l.pages.any (·.annots > 0) then nonEmpty := "annots" :: nonEmpty
      if l.pages.any (·.annots > Annot.maxAnnots) then nonEmpty := "annots over the cap" :: nonEmpty
      if !l.saved.isEmpty && (List.range l.pages.length).any (fun i => l.othersOn i > 0) then
        nonEmpty := "others beside ours" :: nonEmpty
  for k in ["layers", "attachments", "icons", "saved", "popups", "dest", "issues", "encrypted",
      "signed", "rotation", "origin", "labels", "annots", "annots over the cap",
      "others beside ours"] do
    f := f + (← check s!"some case has non-empty {k}" (nonEmpty.contains k))
  -- Attachments, byte for byte against `Attachments.decode`, and out of range.
  let tree := Tests.Attachments.treePdf
  let some td := (Api.openBytes tree).toOption | return (← check "attachments fixture opens" false)
  discard <| c.request (.openDoc tree true)
  let entries := (Doc.Attachments.list td.doc limits).entries
  let mut decoded := 0
  for i in [0:entries.length + 1] do
    let r ← c.request (.attachment i)
    match entries[i]?, r with
    | some a, .ok (.attachment b) =>
      match Doc.Attachments.decode td.doc limits a with
      | .ok b' =>
        decoded := decoded + 1
        f := f + (← check s!"attachment {i} ({a.name}): bytes equal Attachments.decode ({b.size})"
          (b == b' && b.size ≤ limits.maxDecodedStreamBytes))
      | .error e => f := f + (← check s!"attachment {i}: worker decoded, in process {Shell.renderError e}" false)
    | some a, .ok (.error .pageFailed m) =>
      match Doc.Attachments.decode td.doc limits a with
      | .error e => f := f + (← check s!"attachment {i} ({a.name}): same error ({m})" (m == Shell.renderError e))
      | .ok _ => f := f + (← check s!"attachment {i}: in process decoded, worker {m}" false)
    | none, .ok (.error .pageFailed m) =>
      f := f + (← check s!"attachment {i} out of range: {m}"
        (m == s!"no attachment {i} (the document lists {entries.length})"))
    | _, r => f := f + (← check s!"attachment {i} ({describe r})" false)
  f := f + (← check s!"some attachments decode ({decoded})" (decoded ≥ 2))
  f := f + (← check "an attachment index of 2^100 is pageFailed"
    (isErr .pageFailed (← c.request (.attachment (2 ^ 100)))))
  -- Malformed facts and attachment frames: refused, the worker keeps serving.
  let payloads : List (String × ByteArray) :=
    [("docFacts with a trailing byte", ⟨#[11, 0]⟩), ("attachment without its index", ⟨#[12]⟩),
     ("attachment with an over-long index", ⟨#[12] ++ (List.replicate 25 (0x80 : UInt8)).toArray⟩),
     ("attachment index then a trailing byte", ⟨#[12, 1, 0]⟩), ("tag 13", ⟨#[13]⟩)]
  for (what, p) in payloads do
    discard <| c.sendRaw (Protocol.header p.size ++ p)
    let r ← c.awaitResponse (some 5000)
    f := f + (← check s!"{what} → malformed ({describe r})" (isErr .malformed r))
  match ← c.request .docFacts (some 30000) with
  | .ok (.docFacts w) => f := f + (← check "still serving facts after malformed frames"
      (w.attachments.entries.length == entries.length))
  | r => f := f + (← check s!"facts after malformed frames ({describe r})" false)
  c.close
  -- The client side: a facts frame above the cap, a cut facts frame, a corrupted facts answer.
  let some sd := (Api.openBytes saved).toOption | return (← check "saved file opens" false)
  let facts : Response := .docFacts (localFacts limits sd.doc)
  let frame := Protocol.encodeFrame Protocol.response facts
  f := f + (← check "a facts frame above the cap is refused (tooLong)"
    (match Protocol.decodeFrame Protocol.response 64 frame 0 with
     | .error (.tooLong _ 64) => true | _ => false))
  f := f + (← check "a cut facts frame is incomplete"
    (match Protocol.decodeFrame Protocol.response (Protocol.responseCap limits)
        (frame.extract 0 (frame.size - 1)) 0 with | .incomplete => true | _ => false))
  f := f + (← check "a facts frame decodes back to the facts"
    (match Protocol.decodeFrame Protocol.response (Protocol.responseCap limits) frame 0 with
     | .ok m _ => m == facts | _ => false))
  let body := Protocol.response.enc facts
  f := f + (← check "a facts answer with a trailing byte is refused"
    (match Protocol.decodeBody Protocol.response (body.push 0) with | .error _ => true | .ok _ => false))
  f := f + (← check "a facts answer cut by one byte is refused"
    (match Protocol.decodeBody Protocol.response (body.extract 0 (body.size - 1)) with
     | .error _ => true | .ok _ => false))
  -- A worker whose answer would exceed its cap (`maxPageSide` 0: a 1 MiB response cap) answers
  -- an error, not a crash, and keeps serving.
  let small : Limits := { limits with maxPageSide := 0 }
  let big := longLabelsPdf 3000 1000
  let c ← spawn exe small
  match ← c.request (.openDoc big true) (some 30000) with
  | .ok (.docInfo 3000 _ _) =>
    let r ← c.request .docFacts (some 30000)
    f := f + (← check s!"facts above the response cap → responseTooLarge ({describe r})"
      (isErr .responseTooLarge r))
    f := f + (← check "the worker serves after a facts answer above the cap"
      (isDoc 3000 (← c.request .info (some 5000))))
    match ← c.request (.openDoc latin true) (some 10000) with
    | .ok (.docInfo _ _ _) =>
      match ← c.request .docFacts (some 10000) with
      | .ok (.docFacts w) => f := f + (← check "a smaller document's facts still fit" (w.pages.length == 1))
      | r => f := f + (← check s!"smaller facts ({describe r})" false)
    | r => f := f + (← check s!"reopen ({describe r})" false)
  | r => f := f + (← check s!"long-label document opens ({describe r})" false)
  c.close
  return f

/-! ## Task 13.59: the annotation cap counts other programs' annotations at add time -/

/-- The store `s` with `k` more highlights on page index 0 (as the viewers add them), each
followed by the viewers' add-time check of the store after the add (`Marks.Store.capCheck` with
the facts' `othersOn`, what `Viewer.capCheck` and `FfiMarks.added` call); stops at the first
refusal. Returns the store before the refused add (or after the `k`th), how many adds were
accepted and the refusal text. -/
def addUntilRefused (facts : Protocol.DocFacts) (s : Shell.App.Marks.Store) (k : Nat) :
    Shell.App.Marks.Store × Nat × Option String := Id.run do
  let mut s := s
  for i in [0:k] do
    match s.addHighlight 0 .yellow [⟨20 + 45 * (i : Rat), 100, 60 + 45 * (i : Rat), 110⟩] with
    | none => return (s, i, some "addHighlight refused")
    | some (s', _) =>
      match s'.capCheck (Shell.App.Xfdf.CommentIndex.ofStore s').commentOf facts.othersOn
          "highlight" 0 with
      | some why => return (s, i, some why)
      | none => s := s'
  return (s, k, none)

/-- One `foreignCap` case: `bytes` opened in the worker; the facts' others on page 1 are
`others`; starting from the store of the facts' saved marks, six highlights are accepted and the
seventh refused (page 1 would hold 4,097); `Save.build` saves the six and refuses the seven with
the writer's `capText`. -/
def foreignCase (c : Client) (name : String) (bytes : ByteArray) (others : Nat) : IO Nat := do
  let limits := Limits.default
  let mut f := 0
  let some d := (Api.openBytes bytes { limits }).toOption
    | return (← check s!"{name}: opens in process" false)
  let r0 ← c.request (.openDoc bytes true) (some 30000)
  unless isDoc d.pageCount r0 do return (← check s!"{name}: openDoc ({describe r0})" false)
  match ← c.request .docFacts (some 30000) with
  | .ok (.docFacts w) =>
    f := f + (← check s!"{name}: page 1 holds 4,090 annotations ({(w.pages[0]?.map (·.annots))})"
      (w.pages[0]?.map (·.annots) == some 4090))
    f := f + (← check s!"{name}: page 2's indirect /Annots counts 3"
      (w.pages[1]?.map (·.annots) == some 3 && w.othersOn 1 == 3))
    f := f + (← check s!"{name}: others on page 1 = {others} ({w.othersOn 0})" (w.othersOn 0 == others))
    let base := Shell.App.Marks.Store.load w.marks
    let (six, n, why) := addUntilRefused w base 7
    f := f + (← check s!"{name}: six adds accepted, the seventh refused ({n}, {why})"
      (n == 6 && why == some (Shell.App.Marks.capRefusal "highlight" 0 (Annot.maxAnnots + 1))))
    let seven := match six.addHighlight 0 .yellow [⟨20, 200, 60, 210⟩] with
      | some (s, _) => s
      | none => six
    f := f + (← check s!"{name}: Save.build saves the six"
      (match Shell.App.Save.build limits d.doc six "D:20261205120000Z" .empty with
       | .ok _ => true | .error _ => false))
    match Shell.App.Save.build limits d.doc seven "D:20261205120000Z" .empty with
    | .ok _ => f := f + (← check s!"{name}: Save.build refuses the seven" false)
    | .error e =>
      f := f + (← check s!"{name}: Save.build refuses the seven with capText ({e})"
        (e == Write.Annots.capText 0 (Annot.maxAnnots + 1)))
    return f
  | r => return (← check s!"{name}: docFacts ({describe r})" false)

/-- **Task 13.59**: the viewers' add-time cap check counts other programs' annotations from the
worker's facts and agrees with Save (`foreignCase`) on a page of 4,090 foreign annotations, and on
4,088 foreign ones plus a saved highlight with its comment of ours. -/
def foreignCap (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let c ← spawn exe Limits.default
  f := f + (← foreignCase c "4,090 foreign annotations" (foreignHost 4090) 4090)
  match withSavedComment (foreignHost 4088) with
  | none => f := f + (← check "Save.build writes a commented highlight into the host" false)
  | some out => f := f + (← foreignCase c "4,088 foreign annotations and ours" out 4088)
  c.close
  return f

/-! ## Task 13.13b: save, strict check and preview -/

/-- The fixed IV seed of these checks (64 bytes, the size `Save.freshSeed` gives). -/
def fixedSeed : ByteArray := ⟨((List.range 64).map fun i => (7 * i + 3).toUInt8).toArray⟩

/-- The fixed date of these checks. -/
def saveDate : String := "D:20261205120000Z"

/-- New marks on page 1 after the store's own: a highlight with a comment, a note, free text
and ink. -/
def newMarks (s : Shell.App.Marks.Store := {}) (dy : Rat := 0) : Shell.App.Marks.Store :=
  let (s, _) := (s.addHighlight 0 .green [⟨72, 700 - dy, 200, 712 - dy⟩]).getD (s, 0)
  let (s, _) := s.addNote 0 .yellow "a comment, grüße" (.quads [⟨72, 700 - dy, 200, 712 - dy⟩])
  let (s, _) := s.addNote 0 .blue "a note" (.point ⟨300, 500⟩)
  let (s, _) := s.add 0 .yellow (.freeText "free text" ⟨100, 400⟩ 14 (255, 0, 0))
  let (s, _) := s.add 0 .yellow (.ink [[⟨10, 10⟩, ⟨50, 80⟩, ⟨90, 20⟩]] 3 60 (0, 0, 255))
  s

/-- The saved marks of `d` with the first saved highlight recoloured and the last saved mark
deleted (the edits a preview shows). -/
def editedSaved (limits : Limits) (d : Api.Document) : Shell.App.Marks.Store :=
  let ms := Shell.App.Save.readMarks d.doc limits
  let s := Shell.App.Marks.Store.load ms
  let s := match ms.find? (!·.isNote) with
    | some h => s.recolor h.id .pink
    | none => s
  match ms.getLast? with
  | some m => s.remove m.id
  | none => s

/-- `Save.build`'s output and plan for `store` on `d` computed in process **without** its checks
(`edits`, then `Write.Annots.buildEdits` and `Write.Incremental.writeUpdate` — `writeEdits`
without its cap check, task 13.42): bytes `Save.build` refuses, for `strictCheck`'s refusal
cases. -/
def unchecked (limits : Limits) (d : Api.Document) (store : Shell.App.Marks.Store) :
    Option (ByteArray × Shell.App.Save.Plan) := do
  let plan ← (Shell.App.Save.edits d.doc (Shell.App.Save.scan d.doc limits) store saveDate).toOption
  let (pes, sups, aux) ← (Write.Annots.buildEdits d.doc plan.edits).toOption
  let out ← (Write.Incremental.writeUpdate limits d.doc pes sups aux fixedSeed).toOption
  return (out, plan)

/-- One save case: the worker `c` (document `bytes` open) builds the save of `store`; compared
with the in-process `Save.build` (update = its output minus the original bytes, `bytes ++
update` = its output, the ids = its plan's, a refusal = its message); then the checker `chk` (a
fresh worker, no document) checks `bytes ++ update` and must agree with `Save.checkOutput`
and give `Save.build`'s marks read back. Returns failures and whether the save succeeded. -/
def saveCase (c chk : Client) (name : String) (bytes : ByteArray) (store : Shell.App.Marks.Store)
    (limits : Limits := Limits.default) : IO (Nat × Bool) := do
  let mut f := 0
  let some d := (Api.openBytes bytes { limits }).toOption
    | return (← check s!"{name} opens in process" false, false)
  let r0 ← c.request (.openDoc bytes true) (some 30000)
  unless isDoc d.pageCount r0 do return (← check s!"{name}: openDoc ({describe r0})" false, false)
  let r ← c.request (.saveBuild store saveDate fixedSeed) (some 60000)
  let (st, _) := Serve.answer {} (.openDoc bytes true) limits
  f := f + (← check s!"{name}: the worker's saveBuild answer equals Serve.answer's"
    (match r with
     | .ok w => (Serve.answer st (.saveBuild store saveDate fixedSeed) limits).2 == w
     | .error _ => false))
  match Shell.App.Save.buildPlan limits d.doc store saveDate fixedSeed,
      Shell.App.Save.build limits d.doc store saveDate fixedSeed, r with
  | .ok (out, got, plan), .ok (out', got', n), .ok (.saveUpdate u w g) =>
    f := f + (← check s!"{name}: buildPlan agrees with build" (out == out' && got == got'))
    f := f + (← check s!"{name}: update = Save.build's output minus the original ({u.size} bytes)"
      (u == out.extract bytes.size out.size))
    f := f + (← check s!"{name}: bytes ++ update = Save.build's output ({out.size} bytes)"
      (bytes ++ u == out))
    f := f + (← check s!"{name}: written and deleted ids are the plan's ({w.length} + {g.length} = {n})"
      (w == plan.written && g == plan.gone && w.length + g.length == n))
    -- The strict check in a fresh worker on `bytes ++ update`.
    let rc ← chk.request (.strictCheck (bytes ++ u) store w g) (some 60000)
    match rc, Shell.App.Save.checkOutput limits (bytes ++ u) store w g with
    | .ok (.checked ms), .ok ms' =>
      f := f + (← check s!"{name}: strictCheck's marks = Save.checkOutput's = Save.build's ({ms.length})"
        (ms == ms' && ms == got))
    | rc, _ => f := f + (← check s!"{name}: strictCheck passes ({describe rc})" false)
    return (f, true)
  | .error e, .error e', .ok (.error .pageFailed m) =>
    IO.println s!"  worker save: {name} refused: {m}"
    f := f + (← check s!"{name}: refusal = Save.build's ({m})" (m == e && m == e'))
    return (f, false)
  | _, _, r => return (f + (← check s!"{name}: saveBuild agrees with Save.build ({describe r})" false), false)

/-- One preview case: the worker's `preview` of `store` on `bytes` against `Save.preview`. -/
def previewCase (c : Client) (name : String) (bytes : ByteArray) (store : Shell.App.Marks.Store)
    (limits : Limits := Limits.default) : IO (Nat × Option Nat) := do
  let some d := (Api.openBytes bytes { limits }).toOption
    | return (← check s!"{name} opens in process" false, none)
  let r0 ← c.request (.openDoc bytes true) (some 30000)
  unless isDoc d.pageCount r0 do return (← check s!"{name}: openDoc ({describe r0})" false, none)
  let r ← c.request (.preview store saveDate) (some 60000)
  match Shell.App.Save.preview limits d.doc store saveDate, r with
  | .ok none, .ok (.preview none) => return (0, none)
  | .ok (some pd), .ok (.preview (some u)) =>
    return (← check s!"{name}: bytes ++ preview update = Save.preview's bytes ({u.size} bytes)"
      (bytes ++ u == pd.file.bytes), some u.size)
  | .error e, .ok (.error .pageFailed m) =>
    return (← check s!"{name}: preview refusal = Save.preview's ({m})" (m == e), none)
  | _, r => return (← check s!"{name}: preview agrees with Save.preview ({describe r})" false, none)

/-- Task 13.13b: `saveBuild`, `strictCheck` and `preview` against the in-process `Save.build`,
`Save.checkOutput` and `Save.preview` on golden files, write fixtures, the encrypted fixtures (a
fixed IV seed), a file with saved marks (supersessions and deletions), and the over-cap file
`objstm-annots.pdf` (refused, and `strictCheck` refuses its unchecked output); refusal cases of
the strict check; the seed rule; malformed and oversized frames. -/
def saveCheckPreview (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let limits := Limits.default
  let c ← spawn exe limits
  let chk ← spawn exe limits
  -- Before any open: the save and the preview need the document, the strict check does not.
  f := f + (← check "saveBuild before open is noDocument"
    (isErr .noDocument (← c.request (.saveBuild (newMarks) saveDate fixedSeed))))
  f := f + (← check "preview before open is noDocument"
    (isErr .noDocument (← c.request (.preview (newMarks) saveDate))))
  let latin ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let some saved := withSavedMarks latin | return (← check "Save.build writes marks into latin.pdf" false)
  let some sd := (Api.openBytes saved).toOption | return (← check "saved file opens" false)
  -- Save cases: new marks on files of every kind, and edits of saved marks.
  let mut cases : List (String × ByteArray × Shell.App.Marks.Store) :=
    [("latin.pdf with saved marks: recolour, delete, add", saved, newMarks (editedSaved limits sd) 200),
     ("latin.pdf with saved marks: no change", saved, Shell.App.Marks.Store.load
       (Shell.App.Save.readMarks sd.doc limits)),
     ("latin.pdf: empty store", latin, {})]
  for file in ["Tests/golden/text/latin.pdf", "Tests/golden/text/unicode.pdf",
      "Tests/golden/pages/outline.pdf", "Tests/golden/pages/tree.pdf",
      "Tests/golden/text/enc-aes-128.pdf", "Tests/golden/text/enc-rc4-40.pdf",
      "Tests/fixtures-write/classic.pdf", "Tests/fixtures-write/xrefstream.pdf",
      "Tests/fixtures-write/hybrid.pdf", "Tests/fixtures-write/updated.pdf",
      "Tests/fixtures-write/annots-indirect.pdf", "Tests/fixtures-write/linearized.pdf",
      "Tests/fixtures-write/annots/text.pdf",
      "Tests/fixtures-write/encrypted/aes-128.pdf", "Tests/fixtures-write/encrypted/aes-256.pdf",
      "Tests/fixtures-write/encrypted/aes-256-objstm.pdf",
      "Tests/fixtures-write/encrypted/rc4-40.pdf", "Tests/fixtures-write/encrypted/rc4-128.pdf",
      "Tests/adversarial/encrypted/sig-aesv2.pdf",
      "Tests/adversarial/objstm-annots.pdf"] do
    cases := cases ++ [(file, ← IO.FS.readBinFile file, newMarks)]
  let mut built := 0
  let mut refused : List String := []
  for (name, bytes, store) in cases do
    let (g, ok) ← saveCase c chk name bytes store
    f := f + g
    if ok then built := built + 1 else refused := name :: refused
  IO.println s!"  worker save: {built} of {cases.length} cases built and checked; refused: {refused}"
  f := f + (← check s!"every save case but objstm-annots.pdf builds ({built} of {cases.length})"
    (built + 1 == cases.length))
  f := f + (← check "objstm-annots.pdf (page over the 4,096-annotation cap) is refused"
    (refused.contains "Tests/adversarial/objstm-annots.pdf"))
  -- Same seed, same update; another seed, another ciphertext (AES); the worker never chooses it.
  let aes ← IO.FS.readBinFile "Tests/fixtures-write/encrypted/aes-128.pdf"
  discard <| c.request (.openDoc aes true) (some 30000)
  let seed2 : ByteArray := ⟨(List.replicate 64 (0x5A : UInt8)).toArray⟩
  match ← c.request (.saveBuild newMarks saveDate fixedSeed) (some 60000),
      ← c.request (.saveBuild newMarks saveDate fixedSeed) (some 60000),
      ← c.request (.saveBuild newMarks saveDate seed2) (some 60000) with
  | .ok (.saveUpdate u1 _ _), .ok (.saveUpdate u1' _ _), .ok (.saveUpdate u2 _ _) =>
    f := f + (← check "AES: the same seed gives the same update, another seed another one"
      (u1 == u1' && u1 != u2))
  | r, _, _ => f := f + (← check s!"AES saves with two seeds ({describe r})" false)
  -- An encrypted document with a seed shorter than `Save.seedSize` is refused (no fixed IVs).
  match ← c.request (.saveBuild newMarks saveDate .empty) (some 30000) with
  | .ok (.error .pageFailed m) => f := f + (← check s!"empty seed on an encrypted file is refused ({m})"
      (m == Serve.seedRefusal .empty))
  | r => f := f + (← check s!"empty seed on an encrypted file ({describe r})" false)
  match ← c.request (.saveBuild newMarks saveDate (fixedSeed.extract 0 32)) (some 60000) with
  | .ok (.saveUpdate _ _ _) => pure ()
  | r => f := f + (← check s!"a 32-byte seed is accepted ({describe r})" false)
  -- An unencrypted file needs no seed.
  discard <| c.request (.openDoc latin true) (some 30000)
  match ← c.request (.saveBuild newMarks saveDate .empty) (some 60000) with
  | .ok (.saveUpdate u _ _) => f := f + (← check "no seed needed for an unencrypted file" (u.size > 0))
  | r => f := f + (← check s!"save without a seed ({describe r})" false)
  -- Strict check refusals, each equal to `Save.checkOutput`'s message.
  let objstm ← IO.FS.readBinFile "Tests/adversarial/objstm-annots.pdf"
  let mut refusals : List (String × ByteArray × Shell.App.Marks.Store × List Nat × List Nat) :=
    [("a file that needs repair", needsRepair, {}, [], []),
     ("the original without its update", latin, newMarks, [1, 2, 3, 4, 5], []),
     ("a deleted mark still in the file", saved, Shell.App.Marks.Store.load
       (Shell.App.Save.readMarks sd.doc limits), [], [3]),
     ("a cut file", saved.extract 0 (saved.size - 40), {}, [], [])]
  if let some od := (Api.openBytes objstm).toOption then
    if let some (out, plan) := unchecked limits od newMarks then
      refusals := refusals ++ [("objstm-annots.pdf's written output", out, newMarks, plan.written, plan.gone)]
    else f := f + (← check "objstm-annots.pdf: the writer writes" false)
  else f := f + (← check "objstm-annots.pdf opens" false)
  for (what, b, s, w, g) in refusals do
    let r ← chk.request (.strictCheck b s w g) (some 60000)
    match Shell.App.Save.checkOutput limits b s w g, r with
    | .error e, .ok (.error .pageFailed m) =>
      f := f + (← check s!"strictCheck refuses {what}: {m}" (m == e))
    | _, r => f := f + (← check s!"strictCheck refuses {what} ({describe r})" false)
  if let some od := (Api.openBytes objstm).toOption then
    match Shell.App.Save.build limits od.doc newMarks saveDate fixedSeed,
        unchecked limits od newMarks with
    | .error e, some (out, plan) =>
      -- task 13.42: `Save.build` refuses before the write (the readers' cap, `capText`); the
      -- unchecked output fails `Save.checkOutput`'s read-back, which `strictCheck` repeats
      let capped := match Write.Annots.editCapProblem limits od.doc plan.edits with
        | some (p, n) => e == Write.Annots.capText p n
        | none => false
      f := f + (← check s!"objstm-annots.pdf: Save.build refuses with the cap check ({e})" capped)
      f := f + (← check "objstm-annots.pdf: its unchecked output fails Save.checkOutput"
        (match Shell.App.Save.checkOutput limits out newMarks plan.written plan.gone with
         | .error _ => true
         | .ok _ => false))
    | _, _ => f := f + (← check "objstm-annots.pdf: Save.build refuses" false)
  f := f + (← check "the checker opened no document and still has none"
    (isErr .noDocument (← chk.request .info (some 5000))))
  -- Previews against `Save.preview`.
  let (g1, u1) ← previewCase c "saved marks recoloured and deleted" saved (editedSaved limits sd)
  f := f + g1 + (← check "the preview of edited saved marks has an update" u1.isSome)
  let (g2, u2) ← previewCase c "saved marks unchanged" saved
    (Shell.App.Marks.Store.load (Shell.App.Save.readMarks sd.doc limits))
  f := f + g2 + (← check "no preview without changes to saved marks" u2.isNone)
  let (g3, u3) ← previewCase c "new marks only" latin newMarks
  f := f + g3 + (← check "no preview for new marks only" u3.isNone)
  let (g4, _) ← previewCase c "encrypted, new marks only" aes newMarks
  f := f + g4
  -- Malformed save, check and preview frames: refused, the worker keeps serving.
  let payloads : List (String × ByteArray) :=
    [("saveBuild with a mark count above the bytes left", ⟨#[13, 100]⟩),
     ("saveBuild cut inside the seed", (Protocol.request.enc (.saveBuild {} "" ⟨#[1, 2]⟩)).extract 0 7),
     ("strictCheck without its lists", (Protocol.request.enc (.strictCheck ⟨#[1]⟩ {} [] [])).extract 0 7),
     ("preview with a trailing byte", (Protocol.request.enc (.preview {} "")).push 0),
     ("a mark with colour 9", ⟨#[15, 1, 1, 0, 9]⟩), ("tag 16", ⟨#[16]⟩)]
  for (what, p) in payloads do
    discard <| c.sendRaw (Protocol.header p.size ++ p)
    let r ← c.awaitResponse (some 5000)
    f := f + (← check s!"{what} → malformed ({describe r})" (isErr .malformed r))
  match ← c.request (.saveBuild newMarks saveDate fixedSeed) (some 60000) with
  | .ok (.saveUpdate _ _ _) => pure ()
  | r => f := f + (← check s!"still saving after malformed frames ({describe r})" false)
  -- The client side: an update frame above the cap, a cut one, a corrupted one.
  let ans : Response := .saveUpdate (ByteArray.mk (Array.replicate 1000 7)) [1, 2] [3]
  let frame := Protocol.encodeFrame Protocol.response ans
  f := f + (← check "an update frame above the cap is refused (tooLong)"
    (match Protocol.decodeFrame Protocol.response 64 frame 0 with
     | .error (.tooLong _ 64) => true | _ => false))
  f := f + (← check "a cut update frame is incomplete"
    (match Protocol.decodeFrame Protocol.response (Protocol.responseCap limits)
        (frame.extract 0 (frame.size - 1)) 0 with | .incomplete => true | _ => false))
  let body := Protocol.response.enc ans
  f := f + (← check "an update answer with a trailing byte is refused"
    (match Protocol.decodeBody Protocol.response (body.push 0) with | .error _ => true | .ok _ => false))
  f := f + (← check "an update answer with a corrupted id count is refused"
    (match Protocol.decodeBody Protocol.response (body.set! (body.size - 5) 90) with
     | .error _ => true | .ok _ => false))
  c.close
  chk.close
  -- Oversized requests: a strict check above the cap is not sent by the client; a header above
  -- the cap is `tooLong` and the worker exits.
  let tiny : Limits := { limits with maxInputBytes := 1000 }
  let c ← spawn exe tiny
  match ← c.request (.strictCheck (ByteArray.mk (Array.replicate 2000 0)) {} [] []) with
  | .error .notEncodable => pure ()
  | r => f := f + (← check s!"the client refuses a strict check above requestCap ({describe r})" false)
  match ← c.request (.strictCheck needsRepair {} [] []) (some 10000) with
  | .ok (.error .pageFailed _) => pure ()
  | r => f := f + (← check s!"a small strict check is still answered ({describe r})" false)
  discard <| c.sendRaw (Protocol.header (Protocol.requestCap tiny + 1))
  let r ← c.awaitResponse (some 5000)
  f := f + (← check s!"a save frame header above the cap → tooLong ({describe r})" (isErr .tooLong r))
  let code ← c.waitExit
  f := f + (← check s!"the worker exits 2 after it (got {code})" (code == some 2))
  return f

/-! ## Task 14.9: signature verification through the worker -/

/-- The time the signature fixtures are judged at (2026-12-05 12:00:00Z, as `Tests.Signatures`,
`Tests.Adversarial` and the golden verdict files). -/
def sigNow : Int := 1796472000

/-- **The in-process answer** to `verifySigs anchors now` on `bytes`: `Api.verifySignatures`,
each verdict projected by `WireVerdict.ofVerdict`, or "not verified" with its error's text
(what `Serve.sigAnswerOf` must give, computed here without the worker's code). -/
def localSigs (bytes : ByteArray) (anchors : List ByteArray) (limits : Limits := {}) : Response :=
  match Api.verifySignatures bytes anchors (Core.Sig.X509.Time.ofUnix sigNow) limits with
  | .ok vs => .sigVerdicts (vs.map Protocol.WireVerdict.ofVerdict)
  | .error e => .sigNotVerified e.message

/-- The fields of two wire verdicts that differ (by name), for failure messages. -/
def verdictDiff (a b : Protocol.WireVerdict) : List String :=
  [("fieldName", a.fieldName == b.fieldName), ("page", a.page == b.page),
   ("subFilter", a.subFilter == b.subFilter), ("summary", decide (a.summary = b.summary)),
   ("byteRange", a.byteRange == b.byteRange), ("coverage", a.coverage == b.coverage),
   ("cms", a.cms == b.cms), ("digest", a.digest == b.digest),
   ("signature", a.signature == b.signature), ("ess", a.ess == b.ess),
   ("keyMatch", a.keyMatch == b.keyMatch), ("chain", a.chain == b.chain),
   ("revocation", a.revocation == b.revocation), ("signingTime", a.signingTime == b.signingTime),
   ("dictTime", a.dictTime == b.dictTime), ("signer", a.signer == b.signer),
   ("signerName", a.signerName == b.signerName), ("warnings", a.warnings == b.warnings),
   ("trailerChanges", a.trailerChanges == b.trailerChanges), ("trailing", a.trailing == b.trailing)]
  |>.filterMap fun (n, ok) => if ok then none else some n

/-- A description of a signature answer. -/
def describeSigs : Response → String
  | .sigVerdicts vs => s!"{vs.length} verdicts: {vs.map (·.summaryText)}"
  | .sigNotVerified w => s!"not verified: {w}"
  | r => describe (.ok r)

/-- What the signature cases covered (every kind of verdict data, and "not verified"). -/
structure SigSeen where
  /-- Verdicts compared. -/
  verdicts : Nat := 0
  /-- Files without a verdict. -/
  notVerified : Nat := 0
  /-- Summary kinds seen (`Views.Signatures.summaryKind`). -/
  kinds : List String := []
  /-- A trailer change, unshown bytes, a change list, warnings, a display name, a chain path,
  a claimed signing time, a flaw with detail, a `/M`. -/
  trailer : Bool := false
  unshown : Bool := false
  changes : Bool := false
  warnings : Bool := false
  signerName : Bool := false
  path : Bool := false
  signingTime : Bool := false
  flawDetail : Bool := false
  dictTime : Bool := false

/-- Records what a wire verdict carries. -/
def SigSeen.add (s : SigSeen) (v : Protocol.WireVerdict) : SigSeen :=
  let k := Shell.Views.Signatures.summaryKind v.summary
  { s with
    verdicts := s.verdicts + 1
    kinds := if s.kinds.contains k then s.kinds else s.kinds ++ [k]
    trailer := s.trailer || !v.trailerChanges.isEmpty
    unshown := s.unshown || v.trailing != 0
    changes := s.changes || (match v.coverage with | .ok _ _ (_ :: _) => true | _ => false)
    warnings := s.warnings || !v.warnings.isEmpty
    signerName := s.signerName || v.signerName.isSome
    path := s.path || (match v.chain with | some c => c.path.length ≥ 2 | none => false)
    signingTime := s.signingTime || v.signingTime.isSome
    flawDetail := s.flawDetail || (match v.coverage with | .bad _ d => d != "" | _ => false)
    dictTime := s.dictTime || v.dictTime.isSome }

/-- **One signature case**: open `bytes` in the worker (repair allowed, as the viewers open),
ask `verifySigs anchors sigNow` and compare with the in-process answer (`localSigs`) field for
field, and with `Serve.answer`'s; the texts the shells show agree with the core's. -/
def sigCase (c : Client) (name : String) (bytes : ByteArray) (anchors : List ByteArray)
    (seen : SigSeen) : IO (Nat × SigSeen) := do
  let mut f := 0
  let mut seen := seen
  match ← c.request (.openDoc bytes true) (some 60000) with
  | .ok (.docInfo ..) => pure ()
  | r => return (← check s!"{name}: opens in the worker ({describe r})" false, seen)
  let t0 ← IO.monoMsNow
  let r ← c.request (.verifySigs anchors sigNow) (some 60000)
  let t1 ← IO.monoMsNow
  let inProc := localSigs bytes anchors
  let t2 ← IO.monoMsNow
  let some d := (Api.openBytes bytes).toOption
    | return (f + (← check s!"{name}: opens in process" false), seen)
  let served := (Serve.answer { doc := some d } (.verifySigs anchors sigNow)).2
  match r, inProc with
  | .ok w@(.sigVerdicts ws), .sigVerdicts ls =>
    f := f + (← check s!"{name}: as many verdicts as in process ({ws.length} vs {ls.length})"
      (ws.length == ls.length))
    for (a, b) in ws.zip ls do
      let diff := verdictDiff a b
      f := f + (← check s!"{name}: the worker's verdict equals the in-process one (differs: {diff})"
        diff.isEmpty)
    f := f + (← check s!"{name}: the answer equals the in-process answer" (w == inProc))
    -- the texts the shells show: wire form = core
    let some vs := (Api.verifySignatures bytes anchors (Core.Sig.X509.Time.ofUnix sigNow)).toOption
      | return (f + (← check s!"{name}: in-process verdicts" false), seen)
    for (a, v) in ws.zip vs do
      f := f + (← check s!"{name}: summary, headline, notes, field, trailer texts as the core's"
        (a.summaryText == v.summary.text && a.headline == v.headline && a.notes == v.notes &&
         a.fieldText == Api.SigVerdict.fieldText v &&
         a.trailerChanges.map (·.text) == v.trailerChanges.map (·.text) &&
         a.notes.contains "revocation not checked" && a.revocation == .notChecked))
      seen := seen.add a
    IO.println s!"  worker sigs {name}: {ws.map (·.summaryText)} (worker {t1 - t0} ms, in process {t2 - t1} ms)"
  | .ok w@(.sigNotVerified m), .sigNotVerified m' =>
    f := f + (← check s!"{name}: not verified, as in process ({m} / {m'})" (w == inProc))
    seen := { seen with notVerified := seen.notVerified + 1 }
    IO.println s!"  worker sigs {name}: not verified: {m}"
  | r, _ =>
    f := f + (← check s!"{name}: the worker's answer ({describe r}) equals the in-process one ({describeSigs inProc})" false)
  f := f + (← check s!"{name}: the answer equals Serve.answer's" (r.toOption == some served))
  return (f, seen)

/-- The signature files: the verdict fixtures (anchor `root.der`), a few golden matrix files
(their `root.der`) and adversarial files (anchor `sig-root.der`), two of which do not open
strictly ("not verified"). -/
def sigFiles : IO (List (String × ByteArray × List ByteArray)) := do
  let fx : System.FilePath := "Tests" / "fixtures-sig-verify"
  let gd : System.FilePath := "Tests" / "golden" / "sig"
  let ad : System.FilePath := "Tests" / "adversarial"
  let fxRoot ← IO.FS.readBinFile (fx / "root.der")
  let fxOther ← IO.FS.readBinFile (fx / "other-root.der")
  let gdRoot ← IO.FS.readBinFile (gd / "root.der")
  let adRoot ← IO.FS.readBinFile (ad / "sig-root.der")
  let mut out := []
  for n in ["annotated.pdf", "cades.pdf", "ecdsa.pdf", "expired.pdf", "noattr.pdf",
      "rfc3161.pdf", "rsa.pdf", "sha1.pdf", "tampered.pdf", "x509-sha1.pdf"] do
    out := out ++ [(s!"fixtures-sig-verify/{n}", ← IO.FS.readBinFile (fx / n), [fxRoot])]
  out := out ++ [("fixtures-sig-verify/rsa.pdf, other anchor", ← IO.FS.readBinFile (fx / "rsa.pdf"),
      [fxOther]),
    ("fixtures-sig-verify/rsa.pdf, no anchor", ← IO.FS.readBinFile (fx / "rsa.pdf"), []),
    ("fixtures-sig-verify/rsa.pdf, both anchors", ← IO.FS.readBinFile (fx / "rsa.pdf"),
      [fxOther, fxRoot])]
  for n in ["annotated.pdf", "p256-sha256-sha1.pdf", "rsa2048-pss-sha256-cades.pdf",
      "rsa3072-pkcs1-sha512-cades.pdf"] do
    out := out ++ [(s!"golden/sig/{n}", ← IO.FS.readBinFile (gd / n), [gdRoot])]
  for n in ["sig-control.pdf", "sig-isa-new-page.pdf", "sig-isa-no-xref.pdf",
      "sig-isa-stale-startxref.pdf", "sig-isa-detached-xref.pdf", "sig-shadow-root-swap.pdf",
      "sig-shadow-hide-free.pdf", "sig-tamper-inplace.pdf", "sig-br-overlap.pdf",
      "sig-br-inner-eof.pdf", "sig-br-trailing-junk.pdf", "sig-cert-expired.pdf",
      "sig-cert-self-signed.pdf", "sig-key-swap.pdf", "sig-usf-contents-string.pdf",
      "sig-attr-digest-alg.pdf"] do
    out := out ++ [(s!"adversarial/{n}", ← IO.FS.readBinFile (ad / n), [adRoot])]
  return out

/-- **Task 14.9, `verifySigs`**: on the signature fixtures, golden matrix files and adversarial
files, the worker's answer equals the in-process `Api.verifySignatures` projected by
`WireVerdict.ofVerdict`, field for field (and `Serve.answer`'s); files that do not open strictly
answer "not verified"; every kind of verdict data occurs. Before an open: `noDocument`. Anchors
beyond the limits are refused by the worker and by the session helper; malformed `verifySigs`
frames are `malformed` and the worker keeps serving; the client refuses a verdict frame above
the cap, a cut one and a corrupted one; a header above the cap is `tooLong` and the worker
exits. The session helper (`Session.verifySigs`) gives the same verdicts. -/
def signatures (exe : System.FilePath) : IO Nat := do
  let mut f := 0
  let limits := Limits.default
  let c ← spawn exe limits
  f := f + (← check "verifySigs before open is noDocument"
    (isErr .noDocument (← c.request (.verifySigs [] sigNow) (some 5000))))
  let files ← sigFiles
  let mut seen : SigSeen := {}
  for (name, bytes, anchors) in files do
    let (g, s) ← sigCase c name bytes anchors seen
    f := f + g
    seen := s
  IO.println s!"  worker sigs: {files.length} files, {seen.verdicts} verdicts, {seen.notVerified} not verified; summaries {seen.kinds}"
  f := f + (← check "two files are not verified (sig-isa-no-xref, sig-br-trailing-junk)"
    (seen.notVerified == 2))
  f := f + (← check s!"every summary kind occurs ({seen.kinds})"
    (["validWhole", "validChanged", "validTrailer", "validUnshown", "invalid", "notTrusted",
      "unsupported"].all seen.kinds.contains))
  f := f + (← check "trailer changes, unshown bytes, change lists, warnings, signer names, paths, signing times, flaw details and /M all occur"
    (seen.trailer && seen.unshown && seen.changes && seen.warnings && seen.signerName &&
     seen.path && seen.signingTime && seen.flawDetail && seen.dictTime))
  -- Anchors beyond the limits: refused by the worker (its limits) before any is parsed.
  let rsa ← IO.FS.readBinFile ("Tests" / "fixtures-sig-verify" / "rsa.pdf")
  let root ← IO.FS.readBinFile ("Tests" / "fixtures-sig-verify" / "root.der")
  let small : Limits := { limits with maxSigAnchors := 2, maxSigAnchorBytes := 3 * root.size }
  let cs ← spawn exe small
  discard <| cs.request (.openDoc rsa true) (some 30000)
  match ← cs.request (.verifySigs [root, root, root] sigNow) (some 30000) with
  | .ok (.error .pageFailed m) =>
    f := f + (← check s!"three anchors over a limit of two are refused ({m})"
      (m == Protocol.anchorsRefusal small [root, root, root]))
  | r => f := f + (← check s!"three anchors over a limit of two ({describe r})" false)
  let big : ByteArray := root ++ ByteArray.mk (Array.replicate (2 * root.size + 1) 0)
  match ← cs.request (.verifySigs [big] sigNow) (some 30000) with
  | .ok (.error .pageFailed _) => pure ()
  | r => f := f + (← check s!"anchors over the byte limit are refused ({describe r})" false)
  match ← cs.request (.verifySigs [root, root] sigNow) (some 30000) with
  | .ok r@(.sigVerdicts _) =>
    f := f + (← check "two anchors within the limits are answered as in process"
      (r == localSigs rsa [root, root] small))
  | r => f := f + (← check s!"two anchors within the limits ({describe r})" false)
  cs.close
  -- Malformed verifySigs frames: refused, the worker keeps serving.
  let payloads : List (String × ByteArray) :=
    [("verifySigs without fields", ⟨#[16]⟩),
     ("verifySigs with an anchor count above the bytes left", ⟨#[16, 100]⟩),
     ("verifySigs cut inside an anchor", (Protocol.request.enc (.verifySigs [root] 5)).extract 0 20),
     ("verifySigs without its time", (Protocol.request.enc (.verifySigs [] 5)).extract 0 2),
     ("verifySigs with a trailing byte", (Protocol.request.enc (.verifySigs [] 5)).push 0),
     ("tag 17", ⟨#[17]⟩)]
  for (what, p) in payloads do
    discard <| c.sendRaw (Protocol.header p.size ++ p)
    let r ← c.awaitResponse (some 5000)
    f := f + (← check s!"{what} → malformed ({describe r})" (isErr .malformed r))
  discard <| c.request (.openDoc rsa true) (some 30000)
  match ← c.request (.verifySigs [root] sigNow) (some 30000) with
  | .ok (.sigVerdicts [_]) => pure ()
  | r => f := f + (← check s!"still verifying after malformed frames ({describe r})" false)
  -- The client side: a verdict frame above the cap, a cut one, a corrupted one.
  let ans := localSigs rsa [root]
  let frame := Protocol.encodeFrame Protocol.response ans
  IO.println s!"  worker sigs: the answer for rsa.pdf is {frame.size} bytes"
  f := f + (← check "a verdict frame above the cap is refused (tooLong)"
    (match Protocol.decodeFrame Protocol.response 64 frame 0 with
     | .error (.tooLong _ 64) => true | _ => false))
  f := f + (← check "a cut verdict frame is incomplete"
    (match Protocol.decodeFrame Protocol.response (Protocol.responseCap limits)
        (frame.extract 0 (frame.size - 1)) 0 with | .incomplete => true | _ => false))
  let body := Protocol.response.enc ans
  f := f + (← check "a verdict answer with a trailing byte is refused"
    (match Protocol.decodeBody Protocol.response (body.push 0) with | .error _ => true | .ok _ => false))
  f := f + (← check "a verdict answer with a corrupted summary tag is refused"
    (match Protocol.decodeBody Protocol.response (body.set! 2 0) with
     | .error _ => true | .ok _ => false))
  let nv := Protocol.response.enc (.sigNotVerified "x")
  f := f + (← check "a 'not verified' answer with bad UTF-8 is refused"
    (match Protocol.decodeBody Protocol.response (nv.set! 2 0xC3) with
     | .error _ => true | .ok _ => false))
  -- The session helper: the same verdicts, "not verified", and anchors refused without sending.
  let ses ← Session.start { exe, limits }
  ses.setDoc (some (1, rsa, true))
  match ← ses.verifySigs 1 [root] sigNow with
  | .verdicts vs => f := f + (← check "Session.verifySigs gives the in-process verdicts"
      (Response.sigVerdicts vs == ans))
  | .notVerified w | .failed w => f := f + (← check s!"Session.verifySigs on rsa.pdf ({w})" false)
  let junk ← IO.FS.readBinFile ("Tests" / "adversarial" / "sig-br-trailing-junk.pdf")
  ses.setDoc (some (2, junk, true))
  match ← ses.verifySigs 2 [root] sigNow with
  | .notVerified _ => pure ()
  | .verdicts _ | .failed _ => f := f + (← check "Session.verifySigs: sig-br-trailing-junk is not verified" false)
  match ← ses.verifySigs 2 (List.replicate (limits.maxSigAnchors + 1) .empty) sigNow with
  | .failed w => f := f + (← check s!"Session.verifySigs refuses too many anchors ({w})"
      (w == Protocol.anchorsRefusal limits (List.replicate (limits.maxSigAnchors + 1) .empty)))
  | _ => f := f + (← check "Session.verifySigs refuses too many anchors" false)
  ses.shutdown
  -- A header above the cap: tooLong, and the worker exits.
  discard <| c.sendRaw (Protocol.header (Protocol.requestCap limits + 1))
  let r ← c.awaitResponse (some 5000)
  f := f + (← check s!"a verifySigs header above the cap → tooLong ({describe r})" (isErr .tooLong r))
  let code ← c.waitExit
  f := f + (← check s!"the worker exits 2 after it (got {code})" (code == some 2))
  return f

/-- Run the suite. -/
def run : IO Nat := do
  let some exe ← workerExe
    | check "worker executable at .lake/build/bin/worker (run `lake build worker`)" false
  let mut f := 0
  f := f + (← endToEnd exe)
  f := f + (← malformed exe)
  f := f + (← killAndRestart exe)
  f := f + (← overhead exe)
  f := f + (← textLinksLayers exe)
  f := f + (← startupFlags exe)
  f := f + (← fences exe)
  f := f + (← partialPage exe)
  f := f + (← factsAttachments exe)
  f := f + (← foreignCap exe)
  f := f + (← saveCheckPreview exe)
  f := f + (← signatures exe)
  return f

end SafePdf.Tests.Worker
