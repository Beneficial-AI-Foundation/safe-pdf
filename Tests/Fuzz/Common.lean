import SafePdf

/-!
# Fuzz campaign: shared pieces (Plan.md §6 Phase 0 and Phase 13, §7 items 2–3; tasks 0.6, 13.6, 13.7)

What every fuzz target (`Tests/Fuzz/*.lean`, registered in `Tests/Fuzz/Main.lean`) uses:

* the SplitMix64 generator `Rng` (all randomness of a campaign comes from `--seed`, so a run and
  every input it reports are reproduced by rerunning with the same arguments);
* the byte mutator (`mutate`: bit flips, overwrites, inserts, deletes, block duplication,
  splices) and the repetition mutator of task 13.6 (`Recipe`, `genLongWith`: a unit repeated
  `10^3 .. 9*10^6` times inside a frame, capped at `--long-bytes`);
* the campaign configuration `Config`, seed loading, and the description of a target
  (`Target`): its entry points, their linear budgets, and a generator of `Case`s. A case holds
  the input (hashed for the determinism check), the size its budget scales with, and one
  closure per entry point returning an `Outcome` — the outcome class and, for targets with a
  property (round trips, the writer's C7 counterpart), the violation if there is one.
-/

namespace SafePdf.Fuzz

/-! ## SplitMix64 PRNG -/

/-- SplitMix64 generator state. -/
structure Rng where
  /-- Current state word. -/
  state : UInt64

/-- Advance the generator and return 64 random bits. -/
def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- A random natural number in `[0, n)` (`0` when `n = 0`). -/
def Rng.below (g : Rng) (n : Nat) : Nat × Rng :=
  let (x, g) := g.next
  (if n == 0 then 0 else x.toNat % n, g)

/-- A random byte. -/
def Rng.byte (g : Rng) : UInt8 × Rng :=
  let (x, g) := g.next
  (x.toUInt8, g)

/-- `n` random bytes. -/
def Rng.bytes (g : Rng) (n : Nat) : ByteArray × Rng := Id.run do
  let mut g := g
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    let (b, g') := g.byte
    g := g'
    out := out.push b
  return (out, g)

/-- A random element of `xs` (`d` when empty). -/
def Rng.pick {α : Type} (g : Rng) (xs : Array α) (d : α) : α × Rng :=
  let (i, g) := g.below xs.size
  (xs[i]?.getD d, g)

/-- A coin with probability `1/n` of `true`. -/
def Rng.oneIn (g : Rng) (n : Nat) : Bool × Rng :=
  let (i, g) := g.below n
  (i == 0, g)

/-! ## Byte mutations -/

/-- Bytes that tend to matter to a PDF parser. -/
def interesting : Array UInt8 :=
  #[0, 9, 10, 12, 13, 32, 37, 40, 41, 47, 48, 49, 57, 60, 62, 91, 93, 92, 123, 125, 255]

/-- Replace the byte at `i` (no-op when out of range). -/
def setByte (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  ⟨b.data.modify i (fun _ => v)⟩

/-- Apply one random mutation to `b`, possibly using `other` as a splice partner. -/
def mutateOnce (g : Rng) (b other : ByteArray) : ByteArray × Rng :=
  let (op, g) := g.below 7
  let (i, g) := g.below (b.size + 1)
  match op with
  | 0 => -- bit flip
    let (bit, g) := g.below 8
    let old := (b[i]?).getD 0
    (setByte b i (old ^^^ ((1 : UInt8) <<< bit.toUInt8)), g)
  | 1 => -- overwrite with random byte
    let (v, g) := g.byte
    (setByte b i v, g)
  | 2 => -- overwrite with interesting byte
    let (k, g) := g.below interesting.size
    (setByte b i (interesting[k]?.getD 0), g)
  | 3 => -- insert random byte(s)
    let (n, g) := g.below 4
    let (ins, g) := g.bytes (n + 1)
    (b.extract 0 i ++ ins ++ b.extract i b.size, g)
  | 4 => -- delete a run of bytes
    let (n, g) := g.below 16
    (b.extract 0 i ++ b.extract (i + n + 1) b.size, g)
  | 5 => -- duplicate a block
    let (n, g) := g.below 64
    (b.extract 0 (i + n) ++ b.extract i b.size, g)
  | _ => -- splice: prefix of `b`, suffix of `other`
    let (j, g) := g.below (other.size + 1)
    (b.extract 0 i ++ other.extract j other.size, g)

/-- Apply `k` random mutations. -/
def mutate (g : Rng) (b other : ByteArray) : Nat → ByteArray × Rng
  | 0 => (b, g)
  | k + 1 =>
    let (b, g) := mutateOnce g b other
    mutate g b other k

/-- One to eight mutations of a random element of `pool` (spliced with another one), or `dflt`
when the pool is empty. -/
def mutatePick (g : Rng) (pool : Array ByteArray) (dflt : ByteArray := ByteArray.empty) :
    ByteArray × Rng :=
  let (i, g) := g.below pool.size
  let (j, g) := g.below pool.size
  let base := pool[i]?.getD dflt
  let other := pool[j]?.getD dflt
  let (k, g) := g.below 8
  mutate g base other (k + 1)

/-! ## Configuration -/

/-- Campaign configuration (command line, `Tests/Fuzz/Main.lean`). -/
structure Config where
  /-- Number of inputs to try per target. -/
  iters : Nat := 10000
  /-- Per-target overrides of `iters`. -/
  itersFor : List (String × Nat) := []
  /-- PRNG seed. -/
  seed : Nat := 1
  /-- Maximum generated input length in bytes (short inputs). -/
  maxLen : Nat := 4096
  /-- Report inputs whose call takes longer than this many milliseconds. -/
  slowMs : Nat := 100
  /-- Directories of seed files; `none` means each target's defaults. -/
  seedDirs : Option (List String) := none
  /-- Repetition mutator on (task 13.6). -/
  long : Bool := false
  /-- Maximum size of a repetition input in bytes. -/
  longBytes : Nat := 4 <<< 20
  /-- With `--long`: use only the recipe of this name (reproduction, evidence runs). -/
  recipe : Option String := none
  /-- Stop starting iterations after this many seconds, per target (`0`: no limit). -/
  timeLimit : Nat := 0
  /-- Per-target overrides of `timeLimit`. -/
  timeLimitFor : List (String × Nat) := []
  /-- Fixed part of the per-call budget, milliseconds; `none` means each target's own
  (`Target.baseMs`). -/
  budgetBaseMs : Option Nat := none
  /-- Linear part of the per-call budget, microseconds per KiB of input; `0` means the
  per-entry defaults of each target. -/
  budgetUsPerKiB : Nat := 0
  /-- Targets to run (`all`, or names). -/
  targets : List String := ["all"]
  /-- Also generate the inputs of recorded findings (`Tests/Fuzz/findings/`), which the gating
  run leaves out (`--findings`). -/
  findings : Bool := false
  /-- Run the selected targets once on this file instead of a campaign. -/
  replayFile : Option String := none
  /-- Write the input of every failing call into this directory. -/
  dumpDir : Option String := none

/-- The iteration count for target `t`. -/
def Config.itersOf (cfg : Config) (t : String) : Nat :=
  ((cfg.itersFor.find? (·.1 == t)).map (·.2)).getD cfg.iters

/-- The time limit for target `t` (seconds, `0`: none). -/
def Config.timeLimitOf (cfg : Config) (t : String) : Nat :=
  ((cfg.timeLimitFor.find? (·.1 == t)).map (·.2)).getD cfg.timeLimit

/-! ## Seeds -/

/-- Largest seed file read in full; larger files are truncated to this many bytes. -/
def maxSeedBytes : Nat := 1 <<< 20

/-- Collect regular files under `dir` (recursing at most `depth` levels), sorted by path so
the campaign does not depend on directory-listing order. -/
def collectFiles (dir : System.FilePath) : Nat → IO (Array System.FilePath)
  | 0 => return #[]
  | depth + 1 => do
    let mut out := #[]
    for e in (← dir.readDir) do
      if ← e.path.isDir then
        -- Decompression bombs (task 3.6a) decode up to `maxDecodedStreamBytes` by design and
        -- would always show up as slow inputs; they have their own suite (`Tests/Bombs.lean`).
        if e.fileName == "bombs" then continue
        out := out ++ (← collectFiles e.path depth)
      else
        out := out.push e.path
    return out.qsort (fun a b => a.toString < b.toString)

/-- Read the first `maxSeedBytes` bytes of a file. -/
def readPrefix (p : System.FilePath) : IO ByteArray := do
  let h ← IO.FS.Handle.mk p .read
  h.read maxSeedBytes.toUSize

/-- Seed files (path and first `maxSeedBytes` bytes) of the given directories, skipping missing
ones; `tag` names the target in the progress lines. -/
def loadSeedFiles (tag : String) (dirs : List String) :
    IO (Array (System.FilePath × ByteArray)) := do
  let mut out := #[]
  for d in dirs do
    let p : System.FilePath := d
    if !(← p.isDir) then
      IO.println s!"fuzz: [{tag}] seed directory {d} not found, skipping"
      continue
    let files ← collectFiles p 4
    for f in files do
      out := out.push (f, ← readPrefix f)
    IO.println s!"fuzz: [{tag}] {files.size} seed file(s) from {d}"
  return out

/-- Whether `b` starts like a PDF file (`%PDF-` in its first 1024 bytes). -/
def looksPdf (b : ByteArray) : Bool :=
  let pre := (b.extract 0 1024).toList
  let pat : List UInt8 := "%PDF-".toUTF8.toList
  (List.range pre.length).any fun i => (pre.drop i).take pat.length == pat

/-- The stream objects of one opened seed file, at most `perFile`, in object-number order. When
the file also opens as a document, `w` is that document with one object-stream window
(`Doc.withWindow`, 13.53) and every fetch goes through it: a plain `OpenDoc.getObject` loop
decodes a compressed object's container at every fetch (`objstm-redecode.pdf`: about 11 minutes
in each of the `filters` and `fonts` targets). The document comes from the session open
(`Doc.openDocS`, the API's path, with the cached page-tree walk; `Doc.openDoc` walks the page tree
with the uncached fetch, one container decode per page on `page-tree-kids.pdf`), and members are
fetched as the viewer fetches them (`Doc.getObjectV`, 13.57: a container over its share of the
call budget is refused, so `objstm-overshare.pdf`'s 130 MiB containers are not decoded once per
member). `w` is an argument (evaluated once per file), not a `let` captured by a closure, which
compiled code may rebuild per call (13.28). -/
@[noinline] def harvestFile (lim : Limits) (perFile : Nat) (d : Core.Open.OpenDoc)
    (w : Option Core.Doc.Doc) : Array SafePdf.Stream := Id.run do
  let mut out := #[]
  let mut n := 0
  for (num, e) in d.index do
    if n ≥ perFile then break
    let gen := match e with
      | .inUse _ g => g
      | _ => 0
    match e with
    | .free .. => pure ()
    | _ =>
      let r := match w with
        | some doc => doc.getObjectV lim num gen
        | none => d.getObject lim num gen
      if let .ok (.stream s) := r then
        out := out.push s
        n := n + 1
  return out

/-- The stream objects of the seed PDFs that open (strictly or repaired), at most `perFile`
per file, in object-number order: material for the filter and font targets. -/
def harvestStreams (files : Array (System.FilePath × ByteArray)) (perFile : Nat := 400) :
    Array SafePdf.Stream := Id.run do
  let lim := Limits.default
  let mut out := #[]
  for (_, b) in files do
    unless looksPdf b do continue
    match Core.Open.openFile lim b with
    | .error _ => pure ()
    | .ok d =>
      out := out ++ harvestFile lim perFile d ((Core.Doc.openDocS lim b).toOption.map (·.1.withWindow))
  return out

/-- The value of key `k` of a stream dictionary. -/
def skey? (s : SafePdf.Stream) (k : String) : Option PdfObject := s.dict.get? (Name.ofString k)

/-- Whether a stream's `/Filter` is exactly the single filter `f` (a name, or a one-element
array). -/
def hasFilter (s : SafePdf.Stream) (f : String) : Bool :=
  match skey? s "Filter" with
  | some (.name n) => n == Name.ofString f
  | some (.array [.name n]) => n == Name.ofString f
  | _ => false

/-! ## Output helpers -/

/-- Hex dump of at most the first `n` bytes. -/
def hexPrefix (b : ByteArray) (n : Nat) : String :=
  let digits := "0123456789abcdef".toList
  (b.extract 0 n).foldl (init := "") fun s x =>
    s.push (digits[(x >>> 4).toNat]?.getD '?') |>.push (digits[(x &&& 15).toNat]?.getD '?')

/-- FNV-1a fold of a byte array into a running 64-bit hash (for the determinism check). -/
def fnv (h : UInt64) (b : ByteArray) : UInt64 :=
  b.foldl (init := h ^^^ b.size.toUInt64) fun h x => (h ^^^ x.toUInt64) * 0x100000001b3

/-- 64-bit hash as 16 hex digits. -/
def hashHex (hash : UInt64) : String :=
  hexPrefix ⟨#[(hash >>> 56).toUInt8, (hash >>> 48).toUInt8, (hash >>> 40).toUInt8,
    (hash >>> 32).toUInt8, (hash >>> 24).toUInt8, (hash >>> 16).toUInt8,
    (hash >>> 8).toUInt8, hash.toUInt8]⟩ 8

/-! ## Repetition mutator (task 13.6) -/

/-- A repeated shape: `pre`, then `n` copies of the unit, then `post`. With `numbered`, copy `i`
of the unit is `a ++ toString i ++ b`, so every copy differs (distinct dictionary keys). -/
structure Recipe where
  /-- Name, for failure reports. -/
  name : String
  /-- Frame before the repetition. -/
  pre : String
  /-- The unit, or its part before the counter. -/
  a : String
  /-- Part of the unit after the counter (empty unless `numbered`). -/
  b : String := ""
  /-- Frame after the repetition. -/
  post : String
  /-- Put a counter between `a` and `b`. -/
  numbered : Bool := false

/-- `n` copies of `u`. -/
def repeatBytes (u : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (n * u.size)
  for _ in [0:n] do
    out := out ++ u
  return out

/-- The repetition of a recipe's unit, `n` times (counter `0 .. n-1` when numbered). -/
def Recipe.body (r : Recipe) (n : Nat) : ByteArray :=
  if r.numbered then Id.run do
    let ab := r.a.toUTF8
    let bb := r.b.toUTF8
    let mut out := ByteArray.emptyWithCapacity (n * (ab.size + bb.size + 7))
    for i in [0:n] do
      out := out ++ ab ++ (toString i).toUTF8 ++ bb
    return out
  else repeatBytes (r.a ++ r.b).toUTF8 n

/-- Size of one copy of a recipe's unit (counter counted as 7 digits). -/
def Recipe.unitSize (r : Recipe) : Nat :=
  r.a.utf8ByteSize + r.b.utf8ByteSize + (if r.numbered then 7 else 0)

/-- Number of copies: `m * 10^(3+e)` (`m` in 1..9, `e` in 0..3), capped to `cap` bytes. -/
def repCount (g : Rng) (unit cap : Nat) : Nat × Rng :=
  let (e, g) := g.below 4
  let (m, g) := g.below 9
  (max 1 (min ((m + 1) * 10 ^ (3 + e)) (cap / max 1 unit)), g)

/-- A repetition input and a description of it. Cases `0 .. recipes.size-1` are recipes (a
third behind a `%PDF-1.7` header when `pdfHeader`); the next two repeat a token or a short
slice of a random seed at a random position inside that seed. `only` forces one case. -/
def genLongWith (recipes : Array Recipe) (g : Rng) (cap : Nat) (seeds : Array ByteArray)
    (only : Option Nat := none) (pdfHeader : Bool := true) : ByteArray × String × Rng :=
  let (r, g) := g.below (recipes.size + 2)
  let r := only.getD r
  match recipes[r]? with
  | some rc =>
    let (n, g) := repCount g rc.unitSize cap
    let (h, g) := g.below 3
    let pre := if pdfHeader && h == 0 then "%PDF-1.7\n" else ""
    ((pre ++ rc.pre).toUTF8 ++ rc.body n ++ rc.post.toUTF8,
      s!"rep {rc.name} x{n}", g)
  | none =>
    let (i, g) := g.below seeds.size
    let base := seeds[i]?.getD ByteArray.empty
    let (p, g) := g.below (base.size + 1)
    let (l, g) := g.below 32
    let isTok := r == recipes.size
    let len := if isTok then
        -- up to and including the next delimiter, at most 32 bytes
        let tail := (base.extract p (p + 32)).toList
        (tail.takeWhile (fun c => !(c == 32 || c == 10 || c == 13 || c == 47 || c == 91 ||
          c == 60 || c == 40))).length + 1
      else l + 1
    let u := base.extract p (p + len)
    let (n, g) := repCount g (max 1 u.size) cap
    (base.extract 0 p ++ repeatBytes u n ++ base.extract p base.size,
      s!"rep {if isTok then "token" else "slice"} x{n} unit {hexPrefix u 16}", g)

/-- The index of recipe `name` in `recipes` (for `--recipe`). -/
def recipeIndex (recipes : Array Recipe) (name : Option String) : Option Nat :=
  name.bind fun n => recipes.findIdx? (·.name == n)

/-- A short input for a target fed with raw bytes: random bytes (one in four) or a mutated seed,
truncated to `maxLen` unless the seed itself is longer. -/
def genShortBytes (g : Rng) (maxLen : Nat) (pool : Array ByteArray) : ByteArray × String × Rng :=
  let (mode, g) := g.below 4
  if mode == 0 || pool.isEmpty then
    let (n, g) := g.below (maxLen + 1)
    let (b, g) := g.bytes n
    (b, "random", g)
  else
    let (i, g) := g.below pool.size
    let base := pool[i]?.getD ByteArray.empty
    let (b, g) := mutatePick g pool
    let b := if base.size > maxLen then b else b.extract 0 maxLen
    (b, "mutated", g)

/-! ## Targets -/

/-- Outcome class of one call: `0` ok, `1` malformed (including a structural cycle), `2` limit
exceeded, `3` unsupported (including an encrypted document that cannot be decrypted). -/
def classify {α : Type} : Except Error α → Nat
  | .ok _ => 0
  | .error (.malformed ..) => 1
  | .error (.cycle ..) => 1
  | .error (.limitExceeded _) => 2
  | .error (.unsupported _) => 3
  | .error (.encryption _) => 3

/-- What one call of an entry point gave: its outcome class (`classify`) and, for a target
with a property, the violation found (`none`: the property holds). -/
structure Outcome where
  /-- Outcome class. -/
  cls : Nat
  /-- A property violation (a failure of the campaign). -/
  violation : Option String := none
  /-- A violation of a recorded finding (`Tests/Fuzz/findings/`), excluded from the gating
  run: counted and reported, not a failure. -/
  known : Option String := none

/-- An outcome without a property. -/
def Outcome.of {α : Type} (r : Except Error α) : Outcome := ⟨classify r, none, none⟩

/-- One generated test case of a target. -/
structure Case where
  /-- The input, hashed into the campaign's input hash (and dumped on a failure). -/
  input : ByteArray
  /-- The size, in bytes, the linear budget of each call scales with (usually the input's). -/
  work : Nat
  /-- The size the budget of entry point `k` scales with, when it differs from `work`. -/
  workOf : Option (Nat → Nat) := none
  /-- How the case was made (failure reports). -/
  desc : String
  /-- Run entry point `k`: `none` when the entry point does not apply to this case. -/
  run : Nat → Option Outcome

/-- The size the budget of entry point `k` of case `c` scales with. -/
def Case.workFor (c : Case) (k : Nat) : Nat := (c.workOf.map (· k)).getD c.work

/-- A fuzz target: a family of entry points fed from one generator. -/
structure Target where
  /-- Name (`--target`). -/
  name : String
  /-- Entry point names. -/
  entries : Array String
  /-- Linear budget per entry point, microseconds per KiB of `Case.work`. -/
  budgetUs : Array Nat
  /-- Fixed part of the budget of every call, milliseconds. -/
  baseMs : Nat := 1000
  /-- Names of the long-input recipes (`--recipe`). -/
  recipeNames : Array String
  /-- Default seed directories. -/
  seedDirs : List String
  /-- Prepare the generator from the configuration and the seed files. -/
  load : Config → Array (System.FilePath × ByteArray) → IO (Rng → Case × Rng)
  /-- The case of a given input (`--replay FILE`), for targets fed with plain bytes. -/
  replay : Config → ByteArray → Option Case := fun _ _ => none
  /-- Memory cap in MiB (task 13.c3; `0`: none): the growth of the process's resident set over
  its size when the target starts may not exceed it (checked every 50 ms while the target runs,
  on Linux; a failure stops the campaign with exit code 3). -/
  maxRssMiB : Nat := 0

end SafePdf.Fuzz
