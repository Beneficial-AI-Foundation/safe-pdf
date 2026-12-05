import Tests.Fuzz.Common

/-!
# Fuzz target `content`: the content interpreter and runner (Plan.md §6 Phases 5–7, §7; task 13.7)

Generated operator streams run through the content-stream machinery four ways:

* `interpBytes` — tokenizer and interpreter alone (`Core.Content.interpBytes`, no resources);
* `runBytes` — the runner without a document (`Core.Content.runBytes`, `Source.empty`);
* `runBytes@host` — the runner on a page of a host document: the page's resources and the
  document as source (`Core.Text.docSource`), so `Do` expands forms and images, `Tf` selects
  fonts, `gs`, `cs`/`scn`, `sh`, `BDC /OC` resolve;
* `extractPage@host` — text extraction of the same content on the same page
  (`Core.Text.extractPage`: fonts loaded, real glyph advances, layout).

Hosts are the seed PDFs (`Tests/golden`, `Tests/adversarial` by default) that open and have a
page; every case picks a host and a page. Inputs: a generated operator stream (operators drawn
from the whole table of ISO 32000-2 Annex A with well-formed or ill-formed operands; resource
names drawn from the host page's own resource dictionaries, so they resolve), a mutated seed
content stream (the decoded contents of the hosts' pages plus built-in streams), or random
bytes. With `--long`: half the time an operator stream of `10^3 .. 9*10^6` operators drawn from
one to three operators (fresh operands each time), capped at `--long-bytes`; otherwise a
repetition recipe (`recipes`) or a repeated slice of a seed. Every call is total; the target has
no property beyond the linear budget.
-/

namespace SafePdf.Fuzz.Content

open SafePdf SafePdf.Fuzz SafePdf.Core

/-- A host page: the document, the page, and its resource names per category. -/
structure Host where
  /-- File name. -/
  file : String
  /-- The opened document. -/
  doc : Doc.Doc
  /-- The page's resources. -/
  res : Dict
  /-- Resource names (without `/`) of `/Font`, `/XObject`, `/ExtGState`, `/ColorSpace`,
  `/Pattern`, `/Shading`, `/Properties`, in that order. -/
  names : Array (Array String)

/-- Resource categories, in the order of `Host.names`. -/
def categories : Array String :=
  #["Font", "XObject", "ExtGState", "ColorSpace", "Pattern", "Shading", "Properties"]

/-- Limits of the content target (the defaults). -/
def lim : Limits := Limits.default

/-- Resolve one level of indirection. -/
def resolve (doc : Doc.Doc) : PdfObject → PdfObject
  | .ref n g => match doc.file.getObject lim n g with
    | .ok (.obj o) => o
    | .ok (.stream s) => .dict s.dict
    | .error _ => .null
  | o => o

/-- The text of a name. -/
def nameStr (n : Name) : String := (String.fromUTF8? ⟨n.bytes.toArray⟩).getD "?"

/-- The names of resource category `cat` of `res`. -/
def namesIn (doc : Doc.Doc) (res : Dict) (cat : String) : Array String :=
  match (res.get? (Name.ofString cat)).map (resolve doc) with
  | some (.dict d) => (d.map fun (k, _) => nameStr k).toArray
  | _ => #[]

/-- Hosts and the decoded page contents of the seed PDFs (at most `maxPages` pages each). -/
def hostsOf (files : Array (System.FilePath × ByteArray)) : Array Host × Array ByteArray := Id.run do
  let maxPages := 4
  let mut hosts := #[]
  let mut contents := #[]
  for (p, b) in files do
    unless looksPdf b do continue
    match Api.openBytes b with
    | .error _ => pure ()
    | .ok d =>
      let doc := d.doc
      let mut budget := Filter.Budget.init lim
      for page in doc.pages.toList.take maxPages do
        let res := page.resources.getD []
        let names := categories.map (namesIn doc res)
        let file := p.fileName.getD "?"
        hosts := hosts.push { file, doc, res, names }
        let (r, b') := doc.decodeContentsB lim budget page
        budget := b'
        if let .ok parts := r then contents := contents.push (Text.joinParts parts)
  return (hosts, contents)

/-- Built-in content streams. -/
def builtinSeeds : Array ByteArray :=
  #["q 1 0 0 1 10 10 cm 0 0 m 100 0 l 100 100 l h f Q".toUTF8,
    "BT /F1 12 Tf 72 720 Td (Hello) Tj [(W) 120 (orld)] TJ T* (x) ' 1 2 (y) \" ET".toUTF8,
    "/CS0 cs 0.1 0.2 0.3 scn /GS0 gs 0 0 10 10 re W n /Sh0 sh".toUTF8,
    "BI /W 2 /H 2 /BPC 8 /CS /G ID \x00\xff\x80\x7f EI Q".toUTF8,
    "/OC /MC0 BDC /P << /MCID 0 >> BDC EMC EMC BX /Foo zz EX".toUTF8,
    "[3 2] 0 d 2 w 1 J 1 j 4 M 0 0 m 1 2 3 4 5 6 c 7 8 9 10 v 11 12 13 14 y S".toUTF8,
    "/Im0 Do /Fm0 Do 0.5 g 1 0 0 RG 0 0 0 1 k /DeviceRGB CS 1 0 0 SC".toUTF8]

/-! ## Operator stream generator -/

/-- A random PDF number: small integers, decimals, negatives, zero, huge and tiny values. -/
def genNum (g : Rng) : String × Rng :=
  let (k, g) := g.below 10
  match k with
  | 0 => ("0", g)
  | 1 => let (n, g) := g.below 1000000000; (s!"{n}000000", g)
  | 2 => let (n, g) := g.below 10000; (s!"-{n}", g)
  | 3 => let (n, g) := g.below 100000; (s!"0.{n}", g)
  | 4 => let (n, g) := g.below 1000; let (f, g) := g.below 1000; (s!"-{n}.{f}", g)
  | 5 => (".5", g)
  | 6 => let (n, g) := g.below 3; (toString n, g)
  | _ => let (n, g) := g.below 1000; let (f, g) := g.below 100; (s!"{n}.{f}", g)

/-- `n` random numbers separated by spaces. -/
def genNums (g : Rng) : Nat → String × Rng
  | 0 => ("", g)
  | n + 1 =>
    let (x, g) := genNum g
    let (rest, g) := genNums g n
    (x ++ " " ++ rest, g)

/-- A random string operand (literal with escapes, or hexadecimal). -/
def genStr (g : Rng) : String × Rng :=
  let (k, g) := g.below 4
  let (n, g) := g.below 24
  let (bs, g) := g.bytes n
  match k with
  | 0 => ("<" ++ hexPrefix bs n ++ ">", g)
  | 1 => ("(" ++ String.ofList (bs.toList.map fun b =>
      let c := Char.ofNat (32 + b.toNat % 90)
      if c == '(' || c == ')' || c == '\\' then 'x' else c) ++ ")", g)
  | 2 => ("(a\\(b\\)\\101\\n\\\\c)", g)
  | _ => ("(\\377\\376\\000A)", g)

/-- A resource name of category `cat` of the host, or a made-up one. -/
def genRes (g : Rng) (h : Array (Array String)) (cat : Nat) : String × Rng :=
  let ns := h[cat]?.getD #[]
  let (k, g) := g.below 5
  if k == 0 || ns.isEmpty then
    let (n, g) := g.below 4
    (s!"/R{n}", g)
  else
    let (x, g) := g.pick ns ""
    ("/" ++ x, g)

/-- Operators with their operand shapes: a number count, or a special shape (`#`). -/
def ops : Array (String × String) :=
  #[("q", ""), ("Q", ""), ("cm", "6"), ("w", "1"), ("J", "1"), ("j", "1"), ("M", "1"),
    ("d", "#dash"), ("ri", "#name"), ("i", "1"), ("gs", "#gs"),
    ("m", "2"), ("l", "2"), ("c", "6"), ("v", "4"), ("y", "4"), ("h", ""), ("re", "4"),
    ("S", ""), ("s", ""), ("f", ""), ("F", ""), ("f*", ""), ("B", ""), ("B*", ""), ("b", ""),
    ("b*", ""), ("n", ""), ("W", ""), ("W*", ""),
    ("BT", ""), ("ET", ""), ("Tc", "1"), ("Tw", "1"), ("Tz", "1"), ("TL", "1"), ("Tf", "#font"),
    ("Tr", "1"), ("Ts", "1"), ("Td", "2"), ("TD", "2"), ("Tm", "6"), ("T*", ""),
    ("Tj", "#str"), ("TJ", "#tj"), ("'", "#str"), ("\"", "#quote"),
    ("d0", "2"), ("d1", "6"), ("CS", "#cs"), ("cs", "#cs"), ("SC", "#comps"), ("SCN", "#scn"),
    ("sc", "#comps"), ("scn", "#scn"), ("G", "1"), ("g", "1"), ("RG", "3"), ("rg", "3"),
    ("K", "4"), ("k", "4"), ("sh", "#sh"), ("BI", "#inline"), ("Do", "#do"), ("MP", "#name"),
    ("DP", "#dp"), ("BMC", "#name"), ("BDC", "#bdc"), ("EMC", ""), ("BX", ""), ("EX", ""),
    ("zz", "1")]

/-- The operands and operator of one operation `(o, shape)`, then a separator. -/
def genOp (g : Rng) (h : Array (Array String)) (o : String × String) : String × Rng :=
  let (opName, shape) := o
  let (operands, g) : String × Rng := match shape with
    | "#dash" =>
      let (n, g) := g.below 6
      let (xs, g) := genNums g n
      let (p, g) := genNum g
      ("[" ++ xs ++ "] " ++ p ++ " ", g)
    | "#name" => let (n, g) := g.below 3; (s!"/N{n} ", g)
    | "#gs" => let (r, g) := genRes g h 2; (r ++ " ", g)
    | "#font" =>
      let (r, g) := genRes g h 0
      let (s, g) := genNum g
      (r ++ " " ++ s ++ " ", g)
    | "#str" => let (s, g) := genStr g; (s ++ " ", g)
    | "#tj" =>
      let (n, g) := g.below 6
      let rec items (g : Rng) : Nat → String × Rng
        | 0 => ("", g)
        | k + 1 =>
          let (c, g) := g.below 2
          let (x, g) := if c == 0 then genStr g else genNum g
          let (rest, g) := items g k
          (x ++ " " ++ rest, g)
      let (xs, g) := items g n
      ("[" ++ xs ++ "] ", g)
    | "#quote" =>
      let (a, g) := genNums g 2
      let (s, g) := genStr g
      (a ++ s ++ " ", g)
    | "#cs" =>
      let (k, g) := g.below 3
      if k == 0 then
        let (x, g) := g.pick #["/DeviceGray", "/DeviceRGB", "/DeviceCMYK", "/Pattern",
          "/Indexed", "/Lab"] ""
        (x ++ " ", g)
      else let (r, g) := genRes g h 3; (r ++ " ", g)
    | "#comps" => let (n, g) := g.below 5; genNums g n
    | "#scn" =>
      let (n, g) := g.below 5
      let (xs, g) := genNums g n
      let (p, g) := g.below 2
      if p == 0 then let (r, g) := genRes g h 4; (xs ++ r ++ " ", g) else (xs, g)
    | "#sh" => let (r, g) := genRes g h 5; (r ++ " ", g)
    | "#do" => let (r, g) := genRes g h 1; (r ++ " ", g)
    | "#dp" => let (n, g) := g.below 3; (s!"/T{n} << /MCID {n} >> ", g)
    | "#bdc" =>
      let (k, g) := g.below 3
      match k with
      | 0 => let (r, g) := genRes g h 6; ("/OC " ++ r ++ " ", g)
      | 1 => let (n, g) := g.below 9; (s!"/P << /MCID {n} >> ", g)
      | _ => ("/Span << /ActualText (x) >> ", g)
    | "#inline" =>
      let (w, g) := g.below 9
      let (hh, g) := g.below 9
      let (bpc, g) := g.pick #[1, 2, 4, 8, 16, 3] 8
      let (cs, g) := g.pick #["/G", "/RGB", "/CMYK", "/I", "/DeviceN", "/Indexed"] "/G"
      let (f, g) := g.pick #["", "/F /AHx ", "/F /RL ", "/F /A85 ", "/F [/AHx /Fl] ",
        "/F /DCT ", "/F /CCF /DP << /K -1 /Columns 8 >> ", "/IM true "] ""
      let (n, g) := g.below 40
      let (data, g) := g.bytes n
      let data : ByteArray := ⟨data.data.map fun b => if b == 69 then 70 else b⟩  -- no `E` inside
      (s!"/W {w} /H {hh} /BPC {bpc} /CS {cs} {f}ID " ++
        String.ofList (data.toList.map fun b => Char.ofNat b.toNat) ++ " EI", g)
    | s => genNums g (s.toNat?.getD 0)
  if shape == "#inline" then ("BI " ++ operands ++ "\n", g)
  else (operands ++ opName ++ "\n", g)

/-- An operator stream of about `size` bytes drawn from `table`. -/
def genOps (g : Rng) (h : Array (Array String)) (table : Array (String × String)) (size : Nat) :
    ByteArray × Nat × Rng := Id.run do
  let mut g := g
  let mut out := ByteArray.emptyWithCapacity (size + 64)
  let mut n := 0
  while out.size < size do
    let (o, g') := g.pick table ("q", "")
    let (s, g') := genOp g' h o
    g := g'
    out := out ++ s.toUTF8
    n := n + 1
  return (out, n, g)

/-- Long-input recipes (task 13.6 style) specific to content streams. -/
def recipes : Array Recipe :=
  #[{ name := "bt-open", pre := "", a := "BT /F1 1 Tf ", post := "" },
    { name := "bdc-open", pre := "", a := "/OC /MC0 BDC ", post := "" },
    { name := "bmc-emc", pre := "", a := "/A BMC EMC ", post := "" },
    { name := "emc-unbalanced", pre := "", a := "EMC ", post := "" },
    { name := "clip-rects", pre := "", a := "0 0 10 10 re W n ", post := "0 0 1 1 re f" },
    { name := "clip-q", pre := "", a := "q 0 0 10 10 re W n ", post := "0 0 1 1 re f" },
    { name := "dash-long", pre := "[", a := "1 2 ", post := "] 0 d 0 0 m 100 100 l S" },
    { name := "tj-long", pre := "BT /F1 12 Tf [", a := "(a) -10 ", post := "] TJ ET" },
    { name := "string-long", pre := "BT /F1 12 Tf (", a := "ab", post := ") Tj ET" },
    { name := "inline-images", pre := "", a := "BI /W 1 /H 1 /BPC 8 /CS /G ID \x80 EI ",
      post := "" },
    { name := "inline-dict", pre := "BI ", a := "/K", b := " 1 ", post := "/W 1 /H 1 ID \x00 EI",
      numbered := true },
    { name := "do-unknown", pre := "", a := "/X0 Do ", post := "" },
    { name := "gs-unknown", pre := "", a := "/G0 gs ", post := "" },
    { name := "colors", pre := "", a := "0.5 0.2 0.1 rg 1 0 0 0 K ", post := "" },
    { name := "bx-open", pre := "", a := "BX ", post := "" },
    { name := "text-moves", pre := "BT ", a := "1 2 Td T* 0 Tw ", post := "ET" },
    { name := "operands-only", pre := "", a := "1 ", post := "S" },
    { name := "curves-close", pre := "0 0 m ", a := "1 2 3 4 5 6 c h ", post := "B*" },
    { name := "q-cm", pre := "", a := "q 2 0 0 2 0 0 cm ", post := "0 0 1 1 re f" }]

/-- One case: a host page and a content stream. -/
def genCase (cfg : Config) (hosts : Array Host) (pool : Array ByteArray) (g : Rng) :
    Case × Rng :=
  let (hi, g) := g.below hosts.size
  let host := hosts[hi]?
  let h := (host.map (·.names)).getD #[]
  let (mode, g) := g.below 4
  let (input, desc, g) : ByteArray × String × Rng :=
    if cfg.long then
      if mode < 2 && cfg.recipe.isNone then
        let (k, g) := g.below 3
        let (sub, g) := (List.range (k + 1)).foldl (init := (#[], g)) fun (acc, g) _ =>
          let (o, g) := g.pick ops ("q", ""); (acc.push o, g)
        let (n, g) := repCount g 16 cfg.longBytes
        let (b, cnt, g) := genOps g h sub (n * 16)
        (b, s!"ops {",".intercalate (sub.toList.map (·.1))} x{cnt}", g)
      else genLongWith recipes g cfg.longBytes pool (recipeIndex recipes cfg.recipe)
        (pdfHeader := false)
    else if mode < 2 then
      let (n, g) := g.below (cfg.maxLen + 1)
      let (b, cnt, g) := genOps g h ops n
      (b, s!"ops x{cnt}", g)
    else genShortBytes g cfg.maxLen pool
  let run (k : Nat) : Option Outcome :=
    match k with
    | 0 =>
      let r := Content.interpBytes { limits := lim } input
      some ⟨if r.warnings > 0 then 1 else 0, none, none⟩
    | 1 =>
      let env : Content.Env Unit Unit :=
        { cfg := { limits := lim }, src := Content.Source.empty, observe := fun w _ _ _ => w }
      let st := Content.runBytes env [] input () ()
      some ⟨if st.warnings > 0 then 1 else 0, none, none⟩
    | 2 =>
      host.map fun ⟨_, doc, res, _⟩ =>
      let env : Content.Env Filter.Budget Unit :=
        { cfg := { limits := lim }, src := Text.docSource lim doc, observe := fun w _ _ _ => w }
      let st := Content.runBytes env res input (Filter.Budget.init lim) ()
      ⟨if st.truncated then 2 else if st.warnings > 0 then 1 else 0, none, none⟩
    | _ =>
      host.map fun ⟨_, doc, res, _⟩ =>
      let (pt, _) := Text.extractPage lim (Text.docSource lim doc) res input
        (Filter.Budget.init lim)
      ⟨if pt.warnings > 0 then 1 else 0, none, none⟩
  ({ input, work := input.size, desc := s!"host {(host.map (·.file)).getD "-"}, {desc}", run }, g)

/-- Budgets (microseconds per KiB); see the calibration in `docs/oss-fuzz.md`. -/
def budgetUs : Array Nat := #[1500, 1500, 1500, 6000]

/-- The `content` target. -/
def target : Target where
  name := "content"
  entries := #["interpBytes", "runBytes", "runBytes@host", "extractPage@host"]
  budgetUs := budgetUs
  baseMs := 4000
  recipeNames := recipes.map (·.name)
  seedDirs := ["Tests/golden", "Tests/adversarial"]
  load cfg files := do
    let (hosts, contents) := hostsOf files
    let pool := builtinSeeds ++ contents
    IO.println s!"fuzz: [content] host pages={hosts.size} seed streams={pool.size}"
    return genCase cfg hosts pool

end SafePdf.Fuzz.Content
