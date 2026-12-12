import SafePdf.Shell.App.Xfdf

/-!
# XFDF import/export (tasks 9.5d, 9.11, 16.2)

Plan.md §6 Phase 9 ("Persistence — annotations inside the PDF": XFDF stays as import/export).
The pure module `SafePdf.Shell.App.Xfdf` carries most checks as `#guard`s; this suite covers
what needs files or large inputs:

* round trip export → file → import on a store with highlights, notes, a highlight's comment
  and non-ASCII / non-BMP / control-character text: the identity on our marks (ids included);
* the standard comment form (task 9.11): a highlight's comment is exported as `<contents>` and
  a `<popup name="safepdf-mark-H-popup-C">` inside the `<highlight>`, with no `<text>` of its
  own, and comes back with its id; 9.5d's form (a separate `<text>` with `coords`) is still
  imported, as is a foreign popup without our name (fresh id);
* moved notes (task 16.2): a moved point note, a moved selection-note icon (its `rect`) and a
  moved highlight comment (its `<popup rect>`) round-trip through a file on an A4 page box
  given to the importer, the comment stays its highlight's, and re-import adds nothing;
* free text and ink (task 9.9): `<freetext>` with `<contents>` and `<defaultappearance>`,
  `<ink>` with `<inklist><gesture>` — export → file → import is the identity (text with
  markup characters and a non-WinAnsi character, position, size, colour; strokes in order,
  thickness, opacity, colour), and re-import adds nothing;
* the samples under `Tests/xfdf/` in the styles of Acrobat, Foxit, an Okular-style and a
  PDF.js-style variant (each file's header comment says where its conventions come from and
  what it must import): marks, colours, pages, quads, comments, skipped and ignored counts;
* notes near the page edge (task 13.41, finding F1): a note clicked within 20 pt of the right
  or bottom edge, and the off-page note of `Tests/Fuzz/findings/xfdf-offpage-note.xfdf`,
  export at their own point (not moved into the page box) and export → file → import into the
  same store adds nothing;
* hostile inputs, each refused with the expected error and within `quickMs`: billion laughs
  and XXE (`<!DOCTYPE`), an undeclared entity, 1,000,000 nested elements, a 7 MiB attribute,
  a 9 MiB file, 100,000 attributes, 300,000 elements.
-/

namespace SafePdf.Tests.Xfdf

open SafePdf.Core.Raster.Geom (Pt Box)
open SafePdf.Shell.App.Marks (Mark Color Store Kind Anchor)
open SafePdf.Shell.App.Xfdf

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) (detail : String := "") : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL xfdf: {what} {detail}"
  return 1

/-- Directory of the samples. -/
def dir : System.FilePath := "Tests" / "xfdf"

/-- Time budget of a hostile input (milliseconds). -/
def quickMs : Nat := 2000

/-- The store of the round trip: two highlights, a note at a point with hostile text, a
highlight's comment, a note anchored to a selection, an empty note. -/
def sample : Store :=
  let s : Store := {}
  let (s, _) := (s.addHighlight 0 .yellow [⟨72.5, 700, 300.125, 712⟩, ⟨72.5, 688, 150, 700⟩]).getD (s, 0)
  let (s, _) := s.addNote 0 .pink "Grüße <&> \"q\" 'a' ]]> &amp;\n\ttab\r😀 𝔸 日本" (.point ⟨400, 500⟩)
  let (s, _) := (s.addHighlight 3 .green [⟨10, 10, 20, 20⟩]).getD (s, 0)
  let (s, _) := s.addNote 3 .green "its comment" (.quads [⟨10, 10, 20, 20⟩] none)
  let (s, _) := s.addNote 1 .red "on a selection" (.quads [⟨1, 2, 3, 4⟩, ⟨5, 6, 7, 8⟩] none)
  let (s, _) := s.addNote 2 .blue "" (.point ⟨50, 60⟩)
  s

/-- Free text and ink (task 9.9): two text boxes (one multi-line with markup characters and a
non-WinAnsi character) and two drawings (several strokes, a one-point stroke, opacity). -/
def sampleEd : Store :=
  let s : Store := {}
  let (s, _) := s.add 0 .yellow (.freeText "Typed <b> & \"q\" ✓\nsecond line" ⟨72.5, 700.25⟩ 14 (215, 0, 34))
  let (s, _) := s.add 0 .yellow (.freeText "x" ⟨300, 100⟩ 5 (0, 0, 0))
  let (s, _) := s.add 1 .yellow (.ink [[⟨10, 10⟩, ⟨20.25, 30⟩, ⟨40, 35.5⟩], [⟨5, 5⟩]] 3 40 (0, 96, 223))
  let (s, _) := s.add 1 .yellow (.ink [[⟨100, 100⟩, ⟨200, 200⟩]] 20 100 (128, 0, 215))
  s

/-- Whether two stores hold the same marks (ids, pages, colours, kinds), in order. -/
def sameMarks (a b : Store) : Bool :=
  a.marks.size == b.marks.size &&
    (a.marks.toList.zip b.marks.toList).all fun (x, y) => x.id == y.id && sameContent x y

/-- An item as a mark with id 0 (for comparisons). -/
def asMark (it : Item) : Mark := ⟨0, it.page, it.color, it.kind⟩

/-- What a sample must import: the marks (as id-0 marks), the skipped element names, and
the number of ignored elements. -/
structure Expect where
  /-- File name under `dir`. -/
  file : String
  /-- The marks. -/
  marks : List Mark
  /-- Element names of the skipped annotations. -/
  skipped : List String
  /-- Ignored elements outside `<annots>`. -/
  ignored : Nat

/-- The samples and what they import. -/
def samples : List Expect :=
  [ { file := "acrobat.xfdf",
      marks := [⟨0, 0, .yellow, .highlight [⟨72.024, 703.21, 301.66, 715.33⟩]⟩,
                ⟨0, 0, .yellow, .note "Key result — see Table 2\ncheck eq. (3)"
                  (.quads [⟨72.024, 703.21, 301.66, 715.33⟩] none)⟩,
                ⟨0, 1, .yellow, .note "Typo here?" (.point ⟨400.5, 620.25⟩)⟩],
      skipped := ["text", "underline"], ignored := 0 },
    { file := "foxit.xfdf",
      marks := [⟨0, 0, .yellow, .highlight [⟨56.7, 513.2, 540.3, 524.9⟩, ⟨56.7, 500.1, 300, 511.8⟩]⟩,
                ⟨0, 0, .yellow, .note "two lines, with a comment & an ampersand"
                  (.quads [⟨56.7, 513.2, 540.3, 524.9⟩, ⟨56.7, 500.1, 300, 511.8⟩] none)⟩,
                ⟨0, 2, .green, .highlight [⟨100, 100, 200, 112⟩]⟩,
                ⟨0, 2, .pink, .note "Fußnote prüfen" (.point ⟨500, 720⟩)⟩],
      skipped := ["squiggly", "strikeout"], ignored := 0 },
    { file := "okular-style.xfdf",
      marks := [⟨0, 4, .blue, .highlight [⟨90, 400, 250, 412⟩]⟩,
                ⟨0, 4, .blue, .note "a <CDATA> comment & more" (.quads [⟨90, 400, 250, 412⟩] none)⟩,
                ⟨0, 4, .yellow, .note "line one\nline two" (.point ⟨300, 324⟩)⟩,
                ⟨0, 4, .yellow, .ink [[⟨1, 1⟩, ⟨2, 2⟩]] 1 100 (0, 0, 0)⟩],
      skipped := [], ignored := 1 },
    { file := "pdfjs-style.xfdf",
      marks := [⟨0, 0, .red, .highlight [⟨72, 616, 300, 628⟩, ⟨72, 600, 180, 612⟩]⟩,
                ⟨0, 0, .red, .note "📌 pinned\ttab\rand CR — “quotes”"
                  (.quads [⟨72, 616, 300, 628⟩, ⟨72, 600, 180, 612⟩] none)⟩,
                ⟨0, 1, .pink, .highlight [⟨10, 10, 50, 20⟩]⟩,
                ⟨0, 1, .blue, .note "日本語のメモ" (.point ⟨100, 220⟩)⟩,
                ⟨0, 1, .yellow, .freeText "typed" ⟨0, 20⟩ 10 (0, 0, 0)⟩,
                ⟨0, 1, .yellow, .ink [[⟨1, 1⟩, ⟨2, 2⟩]] 1 100 (0, 0, 0)⟩],
      skipped := [], ignored := 0 } ]

/-- Runs `f` and returns its result and the elapsed milliseconds. -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r := f ()
  -- Force the result before taking the time.
  let r ← pure r
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

/-- Checks that `bytes` is refused with an error satisfying `ok`, within `quickMs`. -/
def hostile (what : String) (bytes : ByteArray) (ok : SafePdf.Shell.App.Xfdf.Error → Bool) : IO Nat := do
  let (r, ms) ← timed fun _ => readXfdf {} bytes (pages := some 10)
  match r with
  | .ok _ => check s!"{what} refused" false "(accepted)"
  | .error e =>
    IO.println s!"  xfdf: {what} ({bytes.size} bytes): {e.message} in {ms} ms"
    return (← check s!"{what} error kind" (ok e) e.message) +
      (← check s!"{what} quick" (ms ≤ quickMs) s!"{ms} ms")

/-- Run the suite. -/
def run : IO Nat := do
  let mut failures := 0
  -- 1. Round trip through a file.
  let xml := toXfdf sample (fun i => if i < 5 then some ⟨0, 0, 612, 792⟩ else none)
    "D:20261120120000Z" (some "paper ü.pdf")
  let (h, path) ← IO.FS.createTempFile
  h.putStr xml
  h.flush
  let r ← readFile {} path.toString (pages := some 5)
  IO.FS.removeFile path
  match r with
  | .error e => failures := failures + (← check "round trip reads back" false e)
  | .ok rep =>
    let (s, ids, dups) := importItems {} rep.items
    failures := failures + (← check "round trip identity" (sameMarks s sample))
    failures := failures + (← check "round trip ids" (ids == [1, 2, 3, 4, 5, 6] && dups == 0 &&
      rep.skippedCount == 0 && rep.ignored == 0 && s.nextId == 7 && s.dirty))
    -- Importing the same file again adds nothing.
    let (s2, ids2, dups2) := importItems s rep.items
    failures := failures + (← check "re-import idempotent"
      (ids2.isEmpty && dups2 == 6 && s2.marks.size == 6))
  -- 1m. Moved notes (task 16.2): a point note, a selection note's icon and a highlight's
  -- comment moved; through a file, with the page boxes given to the importer.
  let box (_ : Nat) : Option Box := some ⟨0, 0, 595, 842⟩
  let moved := ((sample.moveNote ⟨0, 0, 595, 842⟩ 2 15 (-7.5)).moveNote ⟨0, 0, 595, 842⟩ 4 100 200)
    |>.moveNote ⟨0, 0, 595, 842⟩ 5 (1 / 7) 0
  let xmlM := toXfdf moved box "D:20261120120000Z" none
  let (h, pathM) ← IO.FS.createTempFile
  h.putStr xmlM
  h.flush
  let rM ← readFile {} pathM.toString (pages := some 5) (boxes := box)
  IO.FS.removeFile pathM
  match rM with
  | .error e => failures := failures + (← check "moved notes read back" false e)
  | .ok rep =>
    let (s, _, _) := importItems {} rep.items
    let ib (st : Store) (id : Nat) := (st.find? id).bind (·.iconBox ⟨0, 0, 595, 842⟩)
    failures := failures + (← check "moved notes round trip" (sameMarks s moved &&
      ib s 2 == some ⟨415, 478.5, 429, 492.5⟩ && ib s 4 == some ⟨120, 206, 134, 220⟩ &&
      ((s.find? 3).bind s.commentOf).map (·.id) == some 4 &&
      ((s.find? 5).map (·.iconMoved)) == some true && ((s.find? 6).map (·.iconMoved)) == some false)
      s!"{reprStr (rep.items.map (·.kind))}")
    failures := failures + (← check "moved comment in its popup's rect"
      ((xmlM.splitOn "<popup page=\"3\" rect=\"120,206,134,220\"").length == 2) xmlM)
    let (_, ids2, _) := importItems s rep.items
    failures := failures + (← check "moved notes re-import adds nothing" ids2.isEmpty)
  -- 1a. Free text and ink (task 9.9).
  let xmlEd := toXfdf sampleEd (fun _ => some ⟨0, 0, 612, 792⟩) "D:20261120120000Z" none
  let (h, pathEd) ← IO.FS.createTempFile
  h.putStr xmlEd
  h.flush
  let rEd ← readFile {} pathEd.toString (pages := some 2)
  IO.FS.removeFile pathEd
  match rEd with
  | .error e => failures := failures + (← check "free text / ink read back" false e)
  | .ok rep =>
    let (s, ids, dups) := importItems {} rep.items
    failures := failures + (← check "free text / ink round trip" (sameMarks s sampleEd &&
      ids == [1, 2, 3, 4] && dups == 0 && rep.skippedCount == 0)
      s!"{reprStr (rep.items.map (·.kind))}")
    let (_, ids2, dups2) := importItems s rep.items
    failures := failures + (← check "free text / ink re-import" (ids2.isEmpty && dups2 == 4))
  failures := failures + (← check "freetext element" ((xmlEd.splitOn (
    "<freetext page=\"0\" rect=\"72.5,658.45,186.064,700.25\" name=\"safepdf-mark-1\" flags=\"print\" " ++
    "date=\"D:20261120120000Z\"><contents>Typed &lt;b&gt; &amp; &quot;q&quot; ✓\nsecond line</contents>" ++
    "<defaultappearance>/Helv 14 Tf 0.8431 0 0.1333 rg</defaultappearance></freetext>")).length == 2) xmlEd)
  failures := failures + (← check "ink element" ((xmlEd.splitOn "\n").any (·.startsWith
    "<ink page=\"1\" rect=\"2,2,43,38.5\" color=\"#0060DF\" name=\"safepdf-mark-3\" flags=\"print\" date=\"D:20261120120000Z\" width=\"3\" opacity=\"0.4\"><inklist><gesture>10,10;20.25,30;40,35.5</gesture><gesture>5,5</gesture></inklist></ink>")))
  -- 1b. The standard comment form (task 9.11): mark 4 is the comment of highlight 3.
  let hl3 := (xml.splitOn "\n").find? (·.startsWith "<highlight page=\"3\"")
  failures := failures + (← check "comment inside its highlight" (hl3.any fun l =>
      l.endsWith ("><contents>its comment</contents><popup page=\"3\" rect=\"10,10,20,20\" " ++
        "name=\"safepdf-mark-3-popup-4\" open=\"no\"/></highlight>")) s!"{hl3}")
  failures := failures + (← check "no separate comment element"
    (!(xml.splitOn "name=\"safepdf-mark-4\"").length > 1 && (xml.splitOn "<text ").length == 4))
  -- 9.5d's form of the same store (the comment as `<text coords>`) imports to the same marks.
  let oldForm := "<xfdf xmlns='http://ns.adobe.com/xfdf/'><annots>" ++
    "<highlight page='3' rect='10,10,20,20' color='#53FFBC' name='safepdf-mark-3' coords='10,20,20,20,10,10,20,10'/>" ++
    "<text page='3' rect='20,0,40,20' color='#53FFBC' name='safepdf-mark-4' icon='Comment' " ++
    "coords='10,20,20,20,10,10,20,10'><contents>its comment</contents></text></annots></xfdf>"
  match readXfdf {} oldForm.toUTF8 (pages := some 5) with
  | .ok rep =>
    let (s, ids, _) := importItems {} rep.items
    let want := (sample.marks.toList.filter fun m => m.id == 3 || m.id == 4)
    failures := failures + (← check "9.5d comment form imports" (ids == [3, 4] &&
      s.marks.toList.length == 2 && (s.marks.toList.zip want).all fun (a, b) => a.id == b.id && sameContent a b &&
      ((s.find? 3).bind s.commentOf).map (·.id) == some 4))
  | .error e => failures := failures + (← check "9.5d comment form imports" false e.message)
  -- A foreign popup name (or none) gives the comment a fresh id; a popup with our name for
  -- another highlight is not taken.
  let foreign := "<xfdf><annots><highlight page='0' coords='0,1,1,1,0,0,1,0' name='safepdf-mark-7'>" ++
    "<contents>c</contents><popup page='0' rect='0,0,1,1' name='safepdf-mark-8-popup-20'/></highlight>" ++
    "<highlight page='0' coords='0,2,1,2,0,0,1,0'><contents>d</contents><popup name='x'/></highlight>" ++
    "</annots></xfdf>"
  match readXfdf {} foreign.toUTF8 with
  | .ok rep => failures := failures + (← check "foreign popup names"
      ((importItems {} rep.items).2.1 == [7, 8, 9, 10] && rep.items.all (·.name != some "safepdf-mark-20")))
  | .error e => failures := failures + (← check "foreign popup names" false e.message)
  -- A page beyond the document is skipped, not an error (the highlight on page 3 with its
  -- comment is one element).
  match readXfdf {} xml.toUTF8 (pages := some 3) with
  | .ok rep => failures := failures + (← check "page bound" (rep.count == 4 &&
      rep.skippedCount == 1 && rep.skipped.all (·.reason == "page 3 is not in the document")))
  | .error e => failures := failures + (← check "page bound" false e.message)
  -- 1c. Notes near the page edge (task 13.41, finding F1): export → file → import into the
  -- same store adds nothing, and the note keeps its point.
  let letterBox : Box := ⟨0, 0, 612, 792⟩
  let edge : Store :=
    let s : Store := {}
    let (s, _) := s.addNote 0 .yellow "near the right edge" (.point ⟨600, 400⟩)
    let (s, _) := s.addNote 0 .green "near the bottom edge" (.point ⟨300, 12.5⟩)
    let (s, _) := s.addNote 1 .blue "in the corner" (.point ⟨611, 1⟩)
    s
  let xmlEdge := toXfdf edge (fun _ => some letterBox) "D:20261205000000Z" (some "paper.pdf")
  let (h, pathEdge) ← IO.FS.createTempFile
  h.putStr xmlEdge
  h.flush
  let rEdge ← readFile {} pathEdge.toString (pages := some 2)
  IO.FS.removeFile pathEdge
  match rEdge with
  | .error e => failures := failures + (← check "edge notes read back" false e)
  | .ok rep =>
    let (s, ids, dups) := importItems edge rep.items
    failures := failures + (← check "edge notes: re-import adds nothing"
      (ids.isEmpty && dups == 3 && s.marks.size == 3 && sameMarks s edge) xmlEdge)
    let (s0, _, _) := importItems {} rep.items
    failures := failures + (← check "edge notes: same points" (sameMarks s0 edge))
  failures := failures + (← check "edge note rect is its own box"
    ((xmlEdge.splitOn "rect=\"600,386,614,400\"").length == 2 &&
      (xmlEdge.splitOn "rect=\"300,-1.5,314,12.5\"").length == 2) xmlEdge)
  -- The minimised fuzz input of F1: a note right of the page box.
  match ← readFile {} "Tests/Fuzz/findings/xfdf-offpage-note.xfdf"
      (pages := some 1) with
  | .error e => failures := failures + (← check "F1 input imports" false e)
  | .ok rep =>
    let (s, _, _) := importItems {} rep.items
    match readXfdf {} (toXfdf s (fun _ => some letterBox) "").toUTF8 (pages := some 1) with
    | .error e => failures := failures + (← check "F1 export reads back" false e.message)
    | .ok rep2 =>
      let (s2, ids2, dups2) := importItems s rep2.items
      failures := failures + (← check "F1: re-import adds nothing"
        (s.marks.size == 1 && ids2.isEmpty && dups2 == 1 && s2.marks.size == 1))
  -- 2. Samples.
  for e in samples do
    match ← readFile {} (dir / e.file).toString (pages := some 10) with
    | .error msg => failures := failures + (← check s!"{e.file} imports" false msg)
    | .ok rep =>
      let got := rep.items.map asMark
      let okMarks := got.length == e.marks.length && (got.zip e.marks).all fun (a, b) => sameContent a b
      failures := failures + (← check s!"{e.file} marks" okMarks
        s!"{reprStr (rep.items.map fun i => (i.page, i.color, i.kind))}")
      failures := failures + (← check s!"{e.file} skipped"
        (rep.skipped.map (·.element) == e.skipped && rep.skippedCount == e.skipped.length)
        s!"{reprStr rep.skipped}")
      failures := failures + (← check s!"{e.file} ignored" (rep.ignored == e.ignored)
        s!"{rep.ignored}")
      let (s, ids, _) := importItems {} rep.items
      failures := failures + (← check s!"{e.file} into a store"
        (ids == (List.range e.marks.length).map (· + 1) && s.marks.size == e.marks.length))
  -- 3. Hostile inputs.
  let file (n : String) : IO ByteArray := IO.FS.readBinFile (dir / n)
  failures := failures + (← hostile "billion laughs" (← file "billion-laughs.xfdf")
    fun | .dtd _ => true | _ => false)
  failures := failures + (← hostile "XXE" (← file "xxe.xfdf") fun | .dtd _ => true | _ => false)
  failures := failures + (← hostile "undeclared entity" (← file "undeclared-entity.xfdf")
    fun | .entity _ "nbsp" => true | _ => false)
  let rep (n : Nat) (s : String) : String := String.join (List.replicate n s)
  failures := failures + (← hostile "1,000,000 nested elements"
    ("<xfdf><annots>" ++ rep 1000000 "<a>").toUTF8 fun | .tooDeep _ 32 => true | _ => false)
  failures := failures + (← hostile "7 MiB attribute"
    ("<xfdf><annots><highlight page='0' coords='" ++ rep (7 * 1024 * 1024) "1" ++ "'/></annots></xfdf>").toUTF8
    fun | .tooLong _ "attribute value" _ => true | _ => false)
  failures := failures + (← hostile "9 MiB file"
    ("<xfdf>" ++ rep (9 * 1024 * 1024) " " ++ "</xfdf>").toUTF8 fun | .tooLarge .. => true | _ => false)
  failures := failures + (← hostile "100,000 attributes"
    ("<xfdf" ++ String.join ((List.range 100000).map (s!" a{·}='1'")) ++ "/>").toUTF8
    fun | .tooManyAttrs _ 32 => true | _ => false)
  failures := failures + (← hostile "300,000 elements"
    ("<xfdf><annots>" ++ rep 300000 "<b/>" ++ "</annots></xfdf>").toUTF8
    fun | .tooManyNodes _ => true | _ => false)
  failures := failures + (← hostile "not UTF-8" (ByteArray.mk #[0xFF, 0xFE, 0x3C, 0x00])
    fun | .notUtf8 => true | _ => false)
  return failures

end SafePdf.Tests.Xfdf
