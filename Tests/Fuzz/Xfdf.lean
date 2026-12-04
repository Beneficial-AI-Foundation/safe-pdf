import Tests.Fuzz.Common
import SafePdf.Shell.App.Xfdf

/-!
# Fuzz target `xfdf`: XFDF import (Plan.md §6 Phase 9, §7; tasks 9.5d, 9.11, 13.7)

Entry points: `Shell.App.Xfdf.parse` (the XML reader: entities, character references, CDATA,
comments, processing instructions, a refused DOCTYPE), `readXfdf` (the reader plus the
annotation walk, 1000 pages) and `import-export` (`readXfdf`, `importItems` into an empty
store, `toXfdf` of that store, `readXfdf` of the export, `importItems` of it into the same
store).

**Property** (`import-export`): the export of what was imported reads back, and importing it
again into the store adds nothing (every item is already there: the import–export–import cycle
is idempotent, as `Tests/Xfdf.lean` checks on fixed samples). Finding F1
(`Tests/Fuzz/findings/README.md`: the export moves a note whose icon box is not inside the page)
is counted as known, not as a failure (`isF1`), unless `--findings` is given.

Inputs: the files of `Tests/xfdf` and generated XFDF documents (random highlights, notes with
point or quad anchors, free text, ink, popups, unknown elements, entities and character
references, CDATA, comments), mutated, or random bytes. With `--long`, the recipes below up to
`--long-bytes` (many annotations, deep or unclosed nesting, long attribute values, long text of
entity references, many attributes) and repeated slices of seeds.
-/

namespace SafePdf.Fuzz.Xfdf

open SafePdf SafePdf.Fuzz
open SafePdf.Shell.App
open SafePdf.Shell.App.Xfdf (Item)

/-- Limits of the XFDF target (the reader's defaults). -/
def xlim : Xfdf.Limits := {}

/-- Pages of the imagined document. -/
def pages : Nat := 1000

/-! ## Generated documents -/

/-- A random coordinate. -/
def coord (g : Rng) : String × Rng :=
  let (k, g) := g.below 6
  match k with
  | 0 => let (n, g) := g.below 800; (toString n, g)
  | 1 => let (n, g) := g.below 800; let (f, g) := g.below 100000; (s!"{n}.{f}", g)
  | 2 => let (n, g) := g.below 100; (s!"-{n}.5", g)
  | 3 => ("1e3", g)
  | 4 => (" 12 ", g)
  | _ => let (n, g) := g.below 612; (s!"{n}.25", g)

/-- `n` coordinates joined by `sep`. -/
def coords (g : Rng) (n : Nat) (sep : String := ",") : String × Rng :=
  let (xs, g) := (List.range n).foldl (init := ([], g)) fun (acc, g) _ =>
    let (x, g) := coord g; (x :: acc, g)
  (sep.intercalate xs, g)

/-- A random text run with markup characters. -/
def text (g : Rng) : String × Rng :=
  let (bad, g) := g.oneIn 20
  if bad then g.pick #["&unknown;", "&#0;", "&#xD800;", "<", "]]>", "&"] ""
  else g.pick #["hello", "a &amp; b &lt;c&gt; &quot;d&quot; &apos;e&apos;", "&#x1F600; &#65;",
    "<![CDATA[x < y & z]]>", "line\r\nnext\rlast", "ü✓ 漢字", "<!-- c -->t",
    "<b>rich</b> <i>text</i>", ""] ""

/-- One random annotation element. -/
def annot (g : Rng) : String × Rng :=
  let (kind, g) := g.below 8
  let (page, g) := g.pick #["0", "1", "999", "1000", "-1", "x", " 2 "] "0"
  let (color, g) := g.pick #["#FFFF00", "#53FFBC", "#ff0000", "#12345", "red", ""] "#FFFF00"
  let (id, g) := g.below 40
  let (rect, g) := coords g 4
  let (nmA, g) := g.pick #[s!" name=\"safepdf-mark-{id}\"", s!" name=\"other-{id}\"", "",
    s!" name=\"safepdf-mark-{id}-popup-{id + 1}\""] ""
  let common := s!"page=\"{page}\" rect=\"{rect}\" color=\"{color}\"{nmA} flags=\"print\""
  let (t, g) := text g
  match kind with
  | 0 | 1 =>
    let (q, g) := g.below 3
    let (cs, g) := coords g (8 * (q + 1))
    let (withC, g) := g.oneIn 2
    let body := if withC then s!"<contents>{t}</contents><popup page=\"{page}\" rect=\"{rect}\"{nmA} open=\"no\"/>" else ""
    (s!"<highlight {common} coords=\"{cs}\">{body}</highlight>\n", g)
  | 2 =>
    let (q, g) := g.below 2
    let (cs, g) := coords g (8 * q)
    let ca := if q == 0 then "" else s!" coords=\"{cs}\""
    (s!"<text {common} icon=\"Comment\"{ca}><contents>{t}</contents></text>\n", g)
  | 3 =>
    let (sz, g) := g.pick #["10", "72", "0", "1000"] "10"
    (s!"<freetext {common}><contents>{t}</contents><defaultappearance>/Helv {sz} Tf 0.1 0.2 0.3 rg</defaultappearance></freetext>\n", g)
  | 4 =>
    let (n, g) := g.below 3
    let (strokes, g) := (List.range (n + 1)).foldl (init := ([], g)) fun (acc, g) _ =>
      let (k, g) := g.below 6
      let (pts, g) := coords g (2 * (k + 1))
      (pts :: acc, g)
    let (w, g) := g.pick #["1", "6", "0", "100"] "1"
    (s!"<ink {common} width=\"{w}\" opacity=\"0.5\"><inklist>" ++
      String.join (strokes.map fun s => s!"<gesture>{s.replace "," ";"}</gesture>") ++ "</inklist></ink>\n", g)
  | 5 => (s!"<square {common}/>\n", g)
  | 6 => (s!"<popup {common} open=\"yes\"/>\n", g)
  | _ => (s!"<x:highlight xmlns:x=\"http://ns.adobe.com/xfdf/\" {common} coords=\"1,2,3,4,5,6,7,8\"/>\n", g)

/-- A random XFDF document of `n` annotations. -/
def doc (g : Rng) (n : Nat) : String × Rng :=
  let (decl, g) := g.pick #["<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n", "", "\uFEFF<?xml version=\"1.0\"?>",
    "<?xml version=\"1.0\"?>", "", "<!-- head -->", "", "<!DOCTYPE xfdf [<!ENTITY e \"x\">]>"] ""
  let (body, g) := (List.range n).foldl (init := ("", g)) fun (acc, g) _ =>
    let (a, g) := annot g; (acc ++ a, g)
  (decl ++ "<xfdf xmlns=\"http://ns.adobe.com/xfdf/\" xml:space=\"preserve\">\n<f href=\"a.pdf\"/>\n<ids original=\"1\" modified=\"2\"/>\n<annots>\n" ++
    body ++ "</annots>\n</xfdf>\n", g)

/-- Long-input recipes. -/
def recipes : Array Recipe :=
  #[{ name := "highlights", pre := "<xfdf><annots>",
      a := "<highlight page=\"0\" rect=\"1,2,3,4\" color=\"#FFFF00\" name=\"safepdf-mark-",
      b := "\" coords=\"1,4,3,4,1,2,3,2\"/>\n", post := "</annots></xfdf>", numbered := true },
    { name := "notes", pre := "<xfdf><annots>", a := "<text page=\"0\" rect=\"1,2,21,22\" color=\"#FFFF00\"><contents>n",
      b := "</contents></text>\n", post := "</annots></xfdf>", numbered := true },
    { name := "nest-open", pre := "<xfdf>", a := "<a>", post := "" },
    { name := "nest-closed", pre := "<xfdf>", a := "<a></a>", post := "</xfdf>" },
    { name := "coords-long", pre := "<xfdf><annots><highlight page=\"0\" rect=\"1,2,3,4\" coords=\"",
      a := "1,4,3,4,1,2,3,2,", post := "1\"/></annots></xfdf>" },
    { name := "entities", pre := "<xfdf><annots><text page=\"0\" rect=\"1,2,3,4\"><contents>",
      a := "&amp;&#x41;", post := "</contents></text></annots></xfdf>" },
    { name := "attrs", pre := "<xfdf><annots><text page=\"0\" ", a := "a", b := "=\"1\" ",
      post := "/></annots></xfdf>", numbered := true },
    { name := "comments", pre := "<xfdf>", a := "<!-- c -->", post := "</xfdf>" },
    { name := "cdata", pre := "<xfdf><annots><text page=\"0\" rect=\"1,2,3,4\"><contents>",
      a := "<![CDATA[x]]>", post := "</contents></text></annots></xfdf>" },
    { name := "gesture", pre := "<xfdf><annots><ink page=\"0\" rect=\"1,2,3,4\" width=\"2\"><inklist><gesture>",
      a := "1,2;3,4;", post := "5,6</gesture></inklist></ink></annots></xfdf>" },
    { name := "unclosed-tag", pre := "<xfdf ", a := "a=\"b\" ", post := "" },
    { name := "pi", pre := "", a := "<?p x?>", post := "<xfdf/>" }]

/-- Built-in seeds. -/
def builtinSeeds : Array ByteArray :=
  #["<xfdf/>".toUTF8, "<?xml version=\"1.0\"?><xfdf><annots></annots></xfdf>".toUTF8]

/-! ## Entry points -/

/-- A note anchored at a point whose icon box (`Marks.noteSize` square, upper-left corner at
the point) is not inside the Letter page box the export uses. -/
def offPageNote (m : Marks.Mark) : Bool :=
  match m.kind with
  | .note _ (.point p) =>
    !(0 ≤ p.x && p.x + Marks.noteSize ≤ 612 && Marks.noteSize ≤ p.y && p.y ≤ 792)
  | _ => false

/-- Finding F1 (`Tests/Fuzz/findings/xfdf-offpage-note.md`): the export moves the icon box of
an off-page note inside the page box, so importing the export adds the note again at the new
place. A cycle whose only additions are point notes, in a store with an off-page note, is that
finding. -/
def isF1 (s s2 : Marks.Store) : Bool :=
  s.marks.any offPageNote &&
    (s2.marks.extract s.marks.size s2.marks.size).all fun m =>
      match m.kind with
      | .note _ (.point _) => true
      | _ => false

/-- The import–export–import cycle (see the module doc). -/
def cycle (findings : Bool) (input : ByteArray) : Outcome :=
  match Xfdf.readXfdf xlim input (some pages) with
  | .error _ => ⟨1, none, none⟩
  | .ok rep =>
    let (s, _, _) := Xfdf.importItems {} rep.items
    let xml := Xfdf.toXfdf s (fun _ => some ⟨0, 0, 612, 792⟩) "D:20261204000000Z"
    match Xfdf.readXfdf xlim xml.toUTF8 (some pages) with
    | .error e => ⟨0, some s!"the export of {s.marks.size} imported marks does not read back: {e.message}", none⟩
    | .ok rep2 =>
      let (s2, ids2, _) := Xfdf.importItems s rep2.items
      if ids2.isEmpty && s2.marks.size == s.marks.size then ⟨0, none, none⟩
      else
        let why := s!"re-importing the export of {s.marks.size} marks adds {ids2.length} \
          (ids {ids2.take 5})"
        if !findings && isF1 s s2 then ⟨0, none, some s!"F1 (off-page note moved by the export): {why}"⟩
        else ⟨0, some why, none⟩

/-- The case of `input`. -/
def caseOf (cfg : Config) (input : ByteArray) (desc : String) : Case :=
  let run (k : Nat) : Option Outcome :=
    some <| match k with
    | 0 => match Xfdf.parse xlim input with
      | .ok _ => ⟨0, none, none⟩
      | .error _ => ⟨1, none, none⟩
    | 1 => match Xfdf.readXfdf xlim input (some pages) with
      | .ok r => ⟨if r.count > 0 then 0 else 1, none, none⟩
      | .error _ => ⟨1, none, none⟩
    | _ => cycle cfg.findings input
  { input, work := input.size, desc, run }

/-- One case. -/
def genCase (cfg : Config) (pool : Array ByteArray) (g : Rng) : Case × Rng :=
  let (mode, g) := g.below 4
  let (input, desc, g) : ByteArray × String × Rng :=
    if cfg.long && (mode < 3 || cfg.recipe.isSome) then
      if mode == 0 && cfg.recipe.isNone then
        let (n, g) := repCount g 200 cfg.longBytes
        let (d, g) := doc g (min n 20000)
        (d.toUTF8, s!"doc x{min n 20000}", g)
      else genLongWith recipes g cfg.longBytes pool (recipeIndex recipes cfg.recipe)
        (pdfHeader := false)
    else if mode < 2 then
      let (n, g) := g.below 12
      let (d, g) := doc g n
      if mode == 0 then (d.toUTF8, s!"doc x{n}", g)
      else let (b, g) := mutate g d.toUTF8 d.toUTF8 2; (b, s!"doc x{n} mutated", g)
    else genShortBytes g cfg.maxLen pool
  (caseOf cfg input desc, g)

/-- Budgets (microseconds per KiB of input); see `docs/oss-fuzz.md`. -/
def budgetUs : Array Nat := #[1000, 3000, 6000]

/-- The `xfdf` target. -/
def target : Target where
  name := "xfdf"
  entries := #["parse", "readXfdf", "import-export"]
  budgetUs := budgetUs
  recipeNames := recipes.map (·.name)
  seedDirs := ["Tests/xfdf"]
  load cfg files := do
    let pool := builtinSeeds ++ files.map (·.2)
    IO.println s!"fuzz: [xfdf] seeds={pool.size}"
    return genCase cfg pool
  replay cfg b := some (caseOf cfg b "replay")

end SafePdf.Fuzz.Xfdf
