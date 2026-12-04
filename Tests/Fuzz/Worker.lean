import Tests.Fuzz.Common
import SafePdf.Shell.Worker.Protocol

/-!
# Fuzz target `worker`: the worker protocol decoders (Plan.md §6 Phase 12, §7; tasks 12.2a, 13.7)

The GUI decodes what a possibly compromised worker sends, so the response decoder sees hostile
bytes; the worker decodes the GUI's requests. Entry points:

| entry | call |
|---|---|
| `response.body` | `Protocol.decodeBody Protocol.response` (what `Client.readResponse` runs on a payload) |
| `response.frame` | `Protocol.decodeFrame Protocol.response (responseCap)` at offset 0 |
| `response.stream` | `Protocol.decodeStream Protocol.response (responseCap)` (a buffer of whole frames) |
| `request.body` | `Protocol.decodeBody Protocol.request` |

**Property** (a round trip): a decoded message is valid (`Codec.valid`), and its encoding
decodes back to the same message (`decodeBody c (c.enc m) = .ok m`; for frames and streams,
every message of the result). A decoded frame ends inside the buffer.

Inputs: encodings of random messages (every response and request constructor; strings with
non-ASCII text, rationals, large natural numbers, nested lists, images), framed or not,
concatenated frames, mutated, or random bytes. With `--long`, messages with `10^3 ..` list
items or pixels up to `--long-bytes` (text with many glyphs, selection indexes, outlines, link
lists, images, a document to open), mutated or not.
-/

namespace SafePdf.Fuzz.Worker

open SafePdf SafePdf.Fuzz
open SafePdf.Shell.Worker.Protocol
open SafePdf.Core.Raster.Geom (Pt Box)

/-- Limits for the caps (the defaults). -/
def lim : Limits := Limits.default

/-! ## Random messages -/

/-- A random natural number (small, or many bytes long). -/
def gNat (g : Rng) : Nat × Rng :=
  let (k, g) := g.below 5
  match k with
  | 0 => (0, g)
  | 1 => g.below 300
  | 2 => let (x, g) := g.next; (x.toNat, g)
  | 3 => let (x, g) := g.next; let (y, g) := g.next; (x.toNat * y.toNat * 1000003, g)
  | _ => g.below 70000

/-- A random rational. -/
def gRat (g : Rng) : Rat × Rng :=
  let (n, g) := gNat g
  let (d, g) := g.below 1000
  let (s, g) := g.oneIn 3
  let q : Rat := (n : Rat) / ((d + 1 : Nat) : Rat)
  (if s then -q else q, g)

/-- A random string. -/
def gStr (g : Rng) : String × Rng :=
  g.pick #["", "a", "hello world", "ü✓ 漢字 😀", "line\nbreak\u0000nul", "safepdf-mark-1",
    "https://example.org/?q=1&r=2"] ""

/-- A random point. -/
def gPt (g : Rng) : Pt × Rng := let (x, g) := gRat g; let (y, g) := gRat g; (⟨x, y⟩, g)

/-- A random box. -/
def gBox (g : Rng) : Box × Rng :=
  let (a, g) := gRat g; let (b, g) := gRat g; let (c, g) := gRat g; let (d, g) := gRat g
  (⟨a, b, c, d⟩, g)

/-- A random optional decimal. -/
def gDec (g : Rng) : Option Decimal × Rng :=
  let (k, g) := g.oneIn 3
  if k then (none, g) else let (m, g) := g.below 100000; let (s, g) := g.below 6
    (some ⟨(m : Int) - 50000, s⟩, g)

/-- A random destination target. -/
def gTarget (g : Rng) : Shell.Worker.Protocol.Target × Rng :=
  let (k, g) := g.below 6
  match k with
  | 0 => (.none, g)
  | 1 =>
    let (p, g) := gNat g
    let (f, g) := g.below 3
    let (a, g) := gDec g
    let (b, g) := gDec g
    (.page p (match f with | 0 => .xyz a b none | 1 => .fitR a b a b | _ => .fit), g)
  | 2 => (.danglingDest .fitB, g)
  | 3 => let (s, g) := gStr g; (.unresolved s, g)
  | 4 => let (s, g) := gStr g; (.uri s, g)
  | _ => let (s, g) := gStr g; (.action s, g)

/-- `n` random elements. -/
def gList {α : Type} (f : Rng → α × Rng) (g : Rng) (n : Nat) : List α × Rng :=
  let (xs, g) := (List.range n).foldl (init := ([], g)) fun (acc, g) _ =>
    let (x, g) := f g; (x :: acc, g)
  (xs.reverse, g)

/-- A random glyph. -/
def gGlyph (g : Rng) : Glyph × Rng :=
  let (t, g) := gStr g; let (o, g) := gPt g; let (b, g) := gBox g; let (s, g) := gRat g
  let (d, g) := g.below 4; let (v, g) := g.oneIn 2; let (i, g) := gNat g; let (q, g) := gNat g
  (⟨t, o, b, s, d, v, i, q⟩, g)

/-- A random response with lists of about `n` items. -/
def gResponse (g : Rng) (n : Nat) : Response × Rng :=
  let (k, g) := g.below 10
  match k with
  | 0 => let (p, g) := gNat g; let (a, g) := g.oneIn 2; let (b, g) := g.oneIn 2; (.docInfo p a b, g)
  | 1 =>
    let (l, g) := gStr g; let (w, g) := gRat g; let (h, g) := gRat g; let (r, g) := g.below 5
    (.pageInfo l w h r, g)
  | 2 =>
    let (w, g) := g.below (n + 2)
    let h := (n + 3) / (w + 1)
    let (bad, g) := g.oneIn 4
    let (px, g) := g.bytes (4 * w * h + (if bad then 3 else 0))
    let (c, g) := g.oneIn 2
    (.image w h px c, g)
  | 3 => let (t, g) := gStr g; let (gs, g) := gList gGlyph g n; (.text t gs, g)
  | 4 =>
    let (xs, g) := gList (fun g =>
      let (t, g) := gStr g; let (d, g) := g.below 10; let (tg, g) := gTarget g
      let (c, g) := g.oneIn 2; let (v, g) := gNat g
      (({ title := t, depth := d, target := tg, count := if c then none else some ((v : Int) - 5) } : OutlineItem), g)) g n
    (.outline xs, g)
  | 5 =>
    let (xs, g) := gList (fun g => let (b, g) := gBox g; let (t, g) := gTarget g; ((⟨b, t⟩ : Link), g)) g n
    (.links xs, g)
  | 6 =>
    let (e, g) := g.pick #[ErrorKind.malformed, .tooLong, .noDocument, .openFailed, .pageFailed,
      .responseTooLarge] .malformed
    let (s, g) := gStr g
    (.error e s, g)
  | 7 => (.bye, g)
  | 8 =>
    let (cs, g) := gList (fun g =>
      let (t, g) := gStr g; let (s, g) := g.pick #["", " ", "\n"] ""; let (b, g) := gBox g
      let (l, g) := gNat g; ((⟨t, s, b, l⟩ : Cell), g)) g n
    let (ds, g) := gList (fun g => g.below 4) g (n / 8 + 1)
    let (hs, g) := gList (fun g => g.oneIn 2) g n
    (.pageIndex cs ds hs, g)
  | _ =>
    let (xs, g) := gList (fun g =>
      let (b, g) := gBox g
      let (k, g) := g.below 6
      let (p, g) := gNat g
      let (q, g) := gRat g
      let (s, g) := gStr g
      let a : Action := match k with
        | 0 => .goto p (some q) none
        | 1 => .uri s
        | 2 => .badPage
        | 3 => .unresolved s
        | 4 => .other s
        | _ => .none
      ((⟨b, a⟩ : ViewLink), g)) g n
    (.viewLinks xs, g)

/-- A random request (a document of about `n` bytes to open). -/
def gRequest (g : Rng) (n : Nat) : Request × Rng :=
  let (k, g) := g.below 10
  let (p, g) := gNat g
  let oc : Core.Doc.OptionalContent.State := { known := [(1, 0), (2, 0)], off := [(2, 0)] }
  match k with
  | 0 => let (b, g) := g.bytes n; let (r, g) := g.oneIn 2; (.openDoc b r, g)
  | 1 => (.info, g)
  | 2 => (.pageInfo p, g)
  | 3 => let (z, g) := gRat g; let (r, g) := g.below 5; let (o, g) := g.oneIn 2
    (.render p z r (if o then some oc else none), g)
  | 4 => let (a, g) := g.oneIn 2; (.text p a, g)
  | 5 => (.outline, g)
  | 6 => (.links p, g)
  | 7 => (.quit, g)
  | 8 => (.pageIndex p none, g)
  | _ => (.viewLinks p, g)

/-! ## Entry points -/

/-- The round-trip property of one decoded message. -/
def roundTrip {α : Type} [DecidableEq α] (c : Codec α) (m : α) : Option String :=
  if !c.valid m then some "decoded message is not valid"
  else match decodeBody c (c.enc m) with
    | .ok m' => if m' = m then none else some "re-encoded message decodes differently"
    | .error _ => some "re-encoded message does not decode"

/-- `decodeBody` with the property. -/
def body {α : Type} [DecidableEq α] (c : Codec α) (b : ByteArray) : Outcome :=
  match decodeBody c b with
  | .ok m => ⟨0, roundTrip c m, none⟩
  | .error _ => ⟨1, none, none⟩

/-- One case. -/
def genCase (cfg : Config) (g : Rng) : Case × Rng :=
  let (n, g) := if cfg.long then repCount g 40 cfg.longBytes else g.below 12
  let (isReq, g) := g.oneIn 4
  let (msg, g) := if isReq then
      let (r, g) := gRequest g (if cfg.long then n * 40 else n * 10)
      (request.enc r, g)
    else
      let (r, g) := gResponse g n
      (response.enc r, g)
  let (mode, g) := g.below 6
  let (input, desc, g) : ByteArray × String × Rng :=
    match mode with
    | 0 => (msg, "message", g)
    | 1 => (header msg.size ++ msg, "frame", g)
    | 2 =>
      let (r2, g) := gResponse g (n / 4)
      let m2 := response.enc r2
      (header msg.size ++ msg ++ header m2.size ++ m2, "two frames", g)
    | 3 => let (k, g) := g.below 4; let (b, g) := mutate g msg msg (k + 1); (b, "message mutated", g)
    | 4 =>
      let f := header msg.size ++ msg
      let (k, g) := g.below 4; let (b, g) := mutate g f f (k + 1); (b, "frame mutated", g)
    | _ => let (b, g) := g.bytes (if cfg.long then n else n * 8); (b, "random", g)
  let cap := responseCap lim
  let run (k : Nat) : Option Outcome :=
    some <| match k with
    | 0 => body response input
    | 1 =>
      match decodeFrame response cap input 0 with
      | .ok m q =>
        ⟨0, if q > input.size then some s!"frame ends at {q}, past the buffer ({input.size})"
          else roundTrip response m, none⟩
      | .incomplete => ⟨1, none, none⟩
      | .error _ => ⟨1, none, none⟩
    | 2 =>
      match decodeStream response cap input with
      | .ok ms => ⟨0, ms.findSome? (roundTrip response), none⟩
      | .error _ => ⟨1, none, none⟩
    | _ => body request input
  ({ input, work := input.size, desc, run }, g)

/-- Budgets (microseconds per KiB of input); see `docs/oss-fuzz.md`. -/
def budgetUs : Array Nat := #[1000, 1000, 1000, 1000]

/-- The `worker` target. -/
def target : Target where
  name := "worker"
  entries := #["response.body", "response.frame", "response.stream", "request.body"]
  budgetUs := budgetUs
  recipeNames := #[]
  seedDirs := []
  load cfg _ := do
    IO.println s!"fuzz: [worker] generated messages (no seed files)"
    return genCase cfg

end SafePdf.Fuzz.Worker
