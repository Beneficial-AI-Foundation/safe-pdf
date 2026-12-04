import Tests.Fuzz.Common

/-!
# Fuzz target `parser` (Plan.md §6 Phase 0, §7 items 2–3; tasks 0.6, 1.10, 13.6)

Calls every parser entry point on generated inputs: `SafePdf.parse` (opens the file, task 2.11),
`SafePdf.parseObjectAt` at offset 0, at a pseudo-random offset and at offset 0 with
`maxObjectDepth := 8`, `SafePdf.parseIndirectAt` at offset 0, `Core.Lex.lexAll`, and
`Core.Content.runBytes` without resources (the 13.1 and 13.2 shapes; the full content target is
`Tests/Fuzz/Content.lean`).

Inputs: random bytes (length uniform in `[0, max-len]`, sometimes behind `%PDF-1.x`) or a
mutated seed (files of the seed directories, default `Tests/adversarial` and `corpus`, plus a few
built-in seeds). With `--long`, three iterations in four use the repetition mutator of 13.6
(`recipes`: tokens, operators, dictionary entries and objects inside a frame where the shape
matters). The generation is the one of tasks 0.6 and 13.6 unchanged, so a campaign's input hash
is the same as before the targets were split into modules.
-/

namespace SafePdf.Fuzz.Parser

open SafePdf.Fuzz

/-- Built-in seeds, so mutation mode has material even without seed directories. -/
def builtinSeeds : Array ByteArray :=
  #["%PDF-1.7\n%\xe2\xe3\xcf\xd3\n1 0 obj\n<< /Type /Catalog >>\nendobj\ntrailer\n<< /Root 1 0 R >>\n%%EOF\n".toUTF8,
    "%PDF-2.0\n".toUTF8,
    "junk before header %PDF-1.4\n".toUTF8,
    "%PDF-".toUTF8,
    "[1 2 0 R << /A (x) /B <00ff> >> /N#20 -3.5 true null]".toUTF8,
    "1 0 obj << /Length 5 >> stream\nhello\nendstream endobj".toUTF8,
    "12 0 obj\n<< /Type /Page /Kids [3 0 R] /Res << /F << /F1 5 0 R >> >> >>\nendobj\n".toUTF8,
    "(a\\(b\\)\\101\\\r\n (n)) <4142 4> /A#42 +.5 -0 [] << >>".toUTF8,
    String.join (List.replicate 300 "[") |>.toUTF8,
    String.join (List.replicate 40 "<< /K [") |>.toUTF8]

/-- Recipes: tokens, operators, dictionary entries and objects, each in a frame where the shape
matters (a path, a dictionary, an array, an indirect object, a file with a trailer, a text
object). `path-lines` is the 13.1 shape, `dict-keys*` the 13.2 shape. -/
def recipes : Array Recipe :=
  #[{ name := "path-lines", pre := "0 0 m ", a := "1 1 l ", post := "f" },
    { name := "path-curves", pre := "0 0 m ", a := "1 2 3 4 5 6 c ", post := "S" },
    { name := "path-rects", pre := "", a := "0 0 1 1 re ", post := "f" },
    { name := "dict-keys", pre := "<< ", a := "/K", b := " 1 ", post := ">>", numbered := true },
    { name := "dict-keys-dup", pre := "<< ", a := "/K 1 ", post := ">>" },
    { name := "dict-keys-content", pre := "/T << ", a := "/K", b := " 1 ", post := ">> BDC",
      numbered := true },
    { name := "dict-keys-indirect", pre := "1 0 obj\n<< ", a := "/K", b := " 1 ",
      post := ">>\nendobj\n", numbered := true },
    { name := "dict-keys-file",
      pre := "%PDF-1.7\n1 0 obj\n<< /Type /Catalog ", a := "/K", b := " 1 ",
      post := ">>\nendobj\ntrailer\n<< /Root 1 0 R >>\n%%EOF\n", numbered := true },
    { name := "array-items", pre := "[ ", a := "1 ", post := "]" },
    { name := "array-open", pre := "", a := "[ ", post := "" },
    { name := "array-nested", pre := "", a := "[ 1 ", post := "" },
    { name := "dict-open", pre := "", a := "<< /A ", post := "" },
    { name := "gs-q", pre := "", a := "q ", post := "" },
    { name := "gs-Q", pre := "q ", a := "Q ", post := "" },
    { name := "text-show", pre := "BT /F1 12 Tf ", a := "(abc) Tj ", post := "ET" },
    { name := "text-array", pre := "BT /F1 12 Tf ", a := "[(a) -20 (b)] TJ ", post := "ET" },
    { name := "cm", pre := "", a := "1 0 0 1 1 1 cm ", post := "0 0 1 1 re f" },
    { name := "objects", pre := "%PDF-1.7\n", a := "", b := " 0 obj\n<< /A [1 2] >>\nendobj\n",
      post := "trailer\n<< /Size 1 >>\n%%EOF\n", numbered := true },
    { name := "xref-entries", pre := "xref\n0 1\n", a := "0000000000 65535 f \n",
      post := "trailer\n<< >>\nstartxref\n0\n%%EOF\n" },
    { name := "comments", pre := "", a := "% c\n", post := "1 0 obj null endobj" },
    { name := "refs", pre := "[", a := "1 0 R ", post := "]" },
    { name := "hex-strings", pre := "[", a := "<41>", post := "]" },
    { name := "string-escapes", pre := "(", a := "\\101", post := ")" },
    { name := "string-parens", pre := "", a := "( ", post := "" },
    { name := "names", pre := "[", a := "/N#20", post := "]" },
    { name := "whitespace", pre := "1 0 obj ", a := " \n", post := "null endobj" },
    { name := "numbers", pre := "[", a := "-0.5 ", post := "]" }]

/-- Generate a short input (random bytes, or a mutated seed) for one iteration. -/
def genShort (g : Rng) (cfg : Config) (seeds : Array ByteArray) : ByteArray × Rng :=
  let (mode, g) := g.below 4
  if mode == 0 then
    -- random bytes, sometimes behind a header
    let (n, g) := g.below (cfg.maxLen + 1)
    let (body, g) := g.bytes n
    let (hdr, g) := g.below 2
    let (minor, g) := g.below 10
    let pre := if hdr == 0 then s!"%PDF-1.{minor}\n".toUTF8 else ByteArray.empty
    ((pre ++ body).extract 0 cfg.maxLen, g)
  else
    let (i, g) := g.below seeds.size
    let (j, g) := g.below seeds.size
    let base := (seeds[i]?.getD ByteArray.empty)
    let other := (seeds[j]?.getD ByteArray.empty)
    let (k, g) := g.below 8
    let (b, g) := mutate g base other (k + 1)
    -- keep large seeds whole (truncating them would never test the full file)
    (if base.size > cfg.maxLen then b else b.extract 0 cfg.maxLen, g)

/-- Generate the input for one iteration and a description of how it was made. With `--long`,
three iterations in four use the repetition mutator (never truncated to `--max-len`). -/
def genInput (g : Rng) (cfg : Config) (seeds : Array ByteArray) :
    ByteArray × String × Rng :=
  -- the extra draw only happens with `--long`, so the smoke profile's inputs are unchanged
  let (w, g) := if cfg.long then g.below 4 else (1, g)
  if cfg.long && w != 0 then
    genLongWith recipes g cfg.longBytes seeds (recipeIndex recipes cfg.recipe)
  else
    let (b, g) := genShort g cfg seeds
    (b, "short", g)

/-- Limits with a small nesting depth, so the depth limit is hit often. -/
def shallowLimits : Limits := { maxObjectDepth := 8 }

/-- Names of the entry points, in the order `runEntry` numbers them. -/
def entryNames : Array String :=
  #["parse", "parseObjectAt@0", "parseObjectAt@rand", "parseObjectAt@0/depth8",
    "parseIndirectAt@0", "lexAll", "runBytes"]

/-- Call entry point `k` on `input` (`pos` is the pseudo-random position) and classify the
result. A lexer error counts as malformed. -/
def runEntry (k : Nat) (input : ByteArray) (pos : Nat) : Nat :=
  match k with
  | 0 => classify (SafePdf.parse input)
  | 1 => classify (SafePdf.parseObjectAt Limits.default input 0)
  | 2 => classify (SafePdf.parseObjectAt Limits.default input pos)
  | 3 => classify (SafePdf.parseObjectAt shallowLimits input 0)
  | 4 => classify (SafePdf.parseIndirectAt Limits.default input 0)
  | 5 => match SafePdf.Core.Lex.lexAll input with
    | .ok _ => 0
    | .error _ => 1
  | _ => -- page content: tokenizer and runner (13.1 path building, 13.2 inline dictionaries)
    let env : SafePdf.Core.Content.Env Unit Unit :=
      { cfg := {}, src := SafePdf.Core.Content.Source.empty, observe := fun w _ _ _ => w }
    let st := SafePdf.Core.Content.runBytes env [] input () ()
    if st.items.size == 0 then 1 else 0

/-- Linear budgets (microseconds per KiB of input), in the order of `entryNames`. Worst rates
measured on the fixed tree (4 MiB repetition inputs, 275 to 333 iterations, loaded 8-core
machine): `parse` 233, `parseObjectAt` 87, `parseIndirectAt` 56, `lexAll` 32. `runBytes` (task
13.29, after unclosed `[` / `<<` runs became linear at well under 1 microsecond per bracket):
251 and 214 in two 240 s runs (1847 and 1821 iterations, seeds 20260128 and 7; worst input `q `
repeated, 4 MiB), 79 in the smoke profile. The defaults are 6 times (`runBytes`, `parse`) to 30
times (`lexAll`) those figures. The rate stays below what the quadratic of 13.1 and 13.2 reaches
at 4 MiB. -/
def budgetUs : Array Nat := #[1500, 1000, 1000, 1000, 1000, 1000, 1500]

/-- The `parser` target. -/
def target : Target where
  name := "parser"
  entries := entryNames
  budgetUs := budgetUs
  recipeNames := recipes.map (·.name)
  seedDirs := ["Tests/adversarial", "corpus"]
  load cfg files := do
    let seeds := builtinSeeds ++ files.map (·.2)
    IO.println s!"fuzz: [parser] seeds={seeds.size}"
    return fun g =>
      let (input, desc, g) := genInput g cfg seeds
      let (pos, g) := g.below (input.size + 1)
      ({ input, work := input.size, desc, run := fun k => some ⟨runEntry k input pos, none, none⟩ }, g)

end SafePdf.Fuzz.Parser
