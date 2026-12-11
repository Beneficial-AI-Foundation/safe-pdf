import Tests.Fuzz.Common

/-!
# Fuzz target `repair`: the repair path (Plan.md §5.4, §6 Phase 2, §7; task 13.7)

Entry points: `SafePdf.Repair.repair` (the scan of R1–R6: object headers, trailers, object
streams), `Core.Open.repairOpen` (the repaired section, decryption set-up, strict validation of
the result) and `Api.openBytes` (strict path, then repair, then the page tree).

**Property** (`headersOk`): every in-use entry of a repaired cross-reference section points at
an object header `num gen obj` of its own object and generation number (R1, R3). Compressed
entries (R6) are not checked.

Inputs: the seed PDFs (`Tests/golden`, `Tests/adversarial`, `Tests/fixtures-write`) with their
cross-reference data broken (junk inserted near the start so every offset is wrong, the tail
with `startxref` cut or overwritten), mutated, or random bytes. With `--long`, the repetition
recipes below (object headers without `endobj`, `trailer` keywords, stream data full of fake
headers, object streams, …) up to `--long-bytes`, and repeated slices of seeds.
-/

namespace SafePdf.Fuzz.Repair

open SafePdf SafePdf.Fuzz SafePdf.Core

/-- Limits of the repair target (the defaults). -/
def lim : Limits := Limits.default

/-- PDF whitespace. -/
def isWs (c : UInt8) : Bool := c == 0 || c == 9 || c == 10 || c == 12 || c == 13 || c == 32

/-- The decimal number at `i` (1–10 digits) and the position after it. -/
def numAt (b : ByteArray) (i : Nat) : Option (Nat × Nat) := Id.run do
  let mut j := i
  let mut v := 0
  while j < b.size && j < i + 11 do
    let c := (b[j]?).getD 0
    if 48 ≤ c && c ≤ 57 then
      v := v * 10 + (c - 48).toNat
      j := j + 1
    else break
  return if j == i then none else some (v, j)

/-- Skip whitespace from `i`. -/
def skipWs (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < b.size && isWs ((b[j]?).getD 0) do j := j + 1
  return j

/-- Whether `num gen obj` starts at `off`. -/
def headerAt (b : ByteArray) (off num gen : Nat) : Bool :=
  match numAt b off with
  | some (n, j) =>
    let j' := skipWs b j
    j' > j && n == num && match numAt b j' with
      | some (g, k) =>
        let k' := skipWs b k
        k' > k && g == gen && b.extract k' (k' + 3) == "obj".toUTF8
      | none => false
  | none => false

/-- The property: the in-use entries of a repaired section point at their headers. -/
def headersOk (b : ByteArray) (sec : Xref.XrefSection) : Option String :=
  sec.entries.findSome? fun (num, e) =>
    match e with
    | .inUse off gen =>
      if headerAt b off num gen then none
      else some s!"entry {num} {gen} at offset {off} is not its object header"
    | _ => none

/-- Long-input recipes (task 13.6 style) for the repair scan. -/
def recipes : Array Recipe :=
  #[{ name := "headers-open", pre := "%PDF-1.7\n", a := "", b := " 0 obj\n<< /A 1\n", post := "",
      numbered := true },
    { name := "headers-same", pre := "%PDF-1.7\n", a := "1 0 obj ", post := "" },
    { name := "objects", pre := "%PDF-1.7\n", a := "", b := " 0 obj\n<< /Type /Catalog >>\nendobj\n",
      post := "%%EOF\n", numbered := true },
    { name := "trailers", pre := "%PDF-1.7\n1 0 obj << /Type /Catalog >> endobj\n",
      a := "trailer\n<< /Root 1 0 R /Size 2 >>\n", post := "%%EOF\n" },
    { name := "trailers-open", pre := "%PDF-1.7\n", a := "trailer << /Root 1 0 R ", post := "" },
    { name := "stream-fake-headers", pre := "%PDF-1.7\n1 0 obj << /Length 2 0 R >> stream\n",
      a := "9 0 obj\n", post := "\nendstream\nendobj\n2 0 obj 10 endobj\n" },
    { name := "streams-unterminated", pre := "%PDF-1.7\n", a := "", b := " 0 obj << /Length 99999 >> stream\nxx\n",
      post := "", numbered := true },
    { name := "objstm", pre := "%PDF-1.7\n", a := "",
      b := " 0 obj << /Type /ObjStm /N 1000000 /First 4 /Length 8 >> stream\n1 0 2 0\nendstream endobj\n",
      post := "trailer << /Root 1 0 R >>\n", numbered := true },
    { name := "xref-streams", pre := "%PDF-1.7\n", a := "",
      b := " 0 obj << /Type /XRef /W [1 2 1] /Size 9 /Length 0 >> stream\n\nendstream endobj\n",
      post := "startxref\n9\n%%EOF\n", numbered := true },
    { name := "encrypt-trailers", pre := "%PDF-1.7\n1 0 obj << /Type /Catalog >> endobj\n",
      a := "trailer << /Root 1 0 R /Encrypt << /Filter /Standard /V 9 >> >>\n", post := "" },
    { name := "endobj", pre := "%PDF-1.7\n1 0 obj null ", a := "endobj\n", post := "" },
    { name := "startxref", pre := "%PDF-1.7\n", a := "startxref\n12345\n%%EOF\n", post := "" },
    { name := "digits", pre := "%PDF-1.7\n", a := "1 2 3 4 5 6 7 8 9 0 ", post := "obj" }]

/-- Break the cross-reference data of a PDF: junk at a random place near the start (every
offset after it is wrong), the tail cut or overwritten. -/
def breakXref (g : Rng) (b : ByteArray) : ByteArray × Rng :=
  let (p, g) := g.below (min b.size 64 + 1)
  let (n, g) := g.below 100
  let (junk, g) := g.bytes (n + 1)
  let b := b.extract 0 p ++ junk ++ b.extract p b.size
  let (t, g) := g.below 3
  match t with
  | 0 => (b.extract 0 (b.size - min b.size 30), g)
  | 1 => let (z, g) := g.bytes 30; (b.extract 0 (b.size - min b.size 30) ++ z, g)
  | _ => (b, g)

/-- One case. -/
def genCase (cfg : Config) (pool : Array ByteArray) (g : Rng) : Case × Rng :=
  let (mode, g) := g.below 4
  let (input, desc, g) : ByteArray × String × Rng :=
    if cfg.long && (mode < 3 || cfg.recipe.isSome) then
      genLongWith recipes g cfg.longBytes pool (recipeIndex recipes cfg.recipe)
    else if mode < 2 then
      let (i, g) := g.below pool.size
      let (b, g) := breakXref g (pool[i]?.getD .empty)
      let (m, g) := g.below 3
      if m == 0 then
        let (b, g) := mutate g b b 2
        (b, "broken xref, mutated", g)
      else (b, "broken xref", g)
    else genShortBytes g cfg.maxLen pool
  let run (k : Nat) : Option Outcome :=
    some <| match k with
    | 0 =>
      match SafePdf.Repair.repair lim input with
      | .ok (sec, _) => ⟨0, headersOk input sec, none⟩
      | .error e => Outcome.of (.error e : Except Error Unit)
    | 1 =>
      match Open.repairOpen lim input with
      | .ok d => ⟨0, headersOk input d.xref, none⟩
      | .error e => Outcome.of (.error e : Except Error Unit)
    | _ =>
      match Api.openBytes input with
      | .ok d => ⟨if d.doc.pageCount > 0 then 0 else 1, none, none⟩
      | .error (.pdf e) => Outcome.of (.error e : Except Error Unit)
      | .error _ => ⟨1, none, none⟩
  ({ input, work := input.size, desc, run }, g)

/-- Budgets (microseconds per KiB of input); see `docs/oss-fuzz.md`. -/
def budgetUs : Array Nat := #[3000, 3000, 3000]

/-- The `repair` target. -/
def target : Target where
  name := "repair"
  entries := #["repair", "repairOpen", "openBytes"]
  budgetUs := budgetUs
  recipeNames := recipes.map (·.name)
  seedDirs := ["Tests/golden", "Tests/adversarial", "Tests/fixtures-write"]
  load cfg files := do
    let pool := (files.filter (looksPdf ·.2)).map (·.2)
    IO.println s!"fuzz: [repair] seed PDFs={pool.size}"
    return genCase cfg pool

end SafePdf.Fuzz.Repair
