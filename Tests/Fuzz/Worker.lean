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

Inputs: encodings of random messages (every response and request constructor, listed
explicitly in `gResponse` and `gRequest`: since tasks 13.13a/13.13b also the document facts with
every kind of fact, attachments, marks stores, Save updates with id lists, strict-check results
and previews; since task 14.9 signature verdicts with every summary and status (`gVerdicts`),
"not verified" answers and `verifySigs` requests with anchors; strings with non-ASCII text, rationals, large natural numbers, nested lists,
images), framed or not,
concatenated frames, mutated, or random bytes. With `--long`, messages with `10^3 ..` list
items or pixels up to `--long-bytes` (text with many glyphs, selection indexes, outlines, link
lists, images, a document to open), mutated or not. Nested lists share that budget (`gMarks`:
`count` marks with lists of about `n / count` items), so a message holds `O(n)` items, never
`n^2` (task 13.c3: the `checked` response once drew `n` marks of about `n` points each, and the
fuzz process grew past 13 GB while generating it); so do a verdict answer's verdicts
(`gVerdicts`) and a request's anchors.

**Memory**: `maxRssMiB := 1024` — the fuzzer fails the run (exit 3) when the process grows more
than 1 GiB while this target runs (`Tests/Fuzz/Main.lean`, `watchMemory`); the long profile peaks
at about 220 MiB (task 13.c3). The decoders never allocate by a decoded length before checking it:
a frame header is checked against the cap before its payload is read (`Wire.readFrame`, in chunks
of at most 1 MiB), and `Codec.bytes`/`Codec.list` check a count against the bytes left first.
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

/-! ### Tasks 13.13a and 13.13b: facts, marks and stores

These messages carry many numbers; `gNat` gives one above the codec's range (`2^140`) about
one time in six, which would make nearly every facts answer or store invalid (an input for the
decoders' error paths, but never a decoded message for the round trip). Their numbers come from
`gNatV`, which keeps `gNat`'s spread within the range. -/

/-- A random natural number within the codec's range. -/
def gNatV (g : Rng) : Nat × Rng := let (x, g) := gNat g; (x % 2 ^ 139, g)

/-- A random rational within the codec's range. -/
def gRatV (g : Rng) : Rat × Rng :=
  let (n, g) := gNatV g
  let (d, g) := g.below 1000
  let (s, g) := g.oneIn 3
  let q : Rat := (n : Rat) / ((d + 1 : Nat) : Rat)
  (if s then -q else q, g)

/-- A random point within the codec's range. -/
def gPtV (g : Rng) : Pt × Rng := let (x, g) := gRatV g; let (y, g) := gRatV g; (⟨x, y⟩, g)

/-- A random box within the codec's range. -/
def gBoxV (g : Rng) : Box × Rng :=
  let (a, g) := gRatV g; let (b, g) := gRatV g; let (c, g) := gRatV g; let (d, g) := gRatV g
  (⟨a, b, c, d⟩, g)

/-- Random raw bytes (a name or title as the core keeps it). -/
def gRaw (g : Rng) : List UInt8 × Rng := let (s, g) := gStr g; (s.toUTF8.toList, g)

/-- A random option. -/
def gOpt {α : Type} (f : Rng → α × Rng) (g : Rng) : Option α × Rng :=
  let (k, g) := g.oneIn 3
  if k then (none, g) else let (x, g) := f g; (some x, g)

/-- A random object reference. -/
def gRef (g : Rng) : (Nat × Nat) × Rng := let (n, g) := gNatV g; let (k, g) := g.below 3; ((n, k), g)

/-- A random list of ids. -/
def gIds (g : Rng) (n : Nat) : List Nat × Rng := let (k, g) := g.below (n + 2); gList gNatV g k

/-- A random highlight colour. -/
def gColor (g : Rng) : Shell.App.Marks.Color × Rng :=
  g.pick #[.yellow, .green, .blue, .pink, .red] .yellow

/-- A random RGB colour (sometimes out of the byte range: the codec carries any number). -/
def gRgb (g : Rng) : Shell.App.Marks.Rgb × Rng :=
  let (r, g) := g.below 256; let (x, g) := g.below 256; let (b, g) := gNatV g; ((r, x, b), g)

/-- A random mark (every kind and anchor) with lists of about `n` items (an ink mark: up to three
strokes of up to `n + 1` points, so at most `3 * (n + 1)` points in all). -/
def gMark (g : Rng) (n : Nat) : Shell.App.Marks.Mark × Rng :=
  let (id, g) := gNatV g; let (p, g) := gNatV g; let (c, g) := gColor g
  let (k, g) := g.below 5
  let (t, g) := gStr g
  let (pt, g) := gPtV g
  match k with
  | 0 => let (qs, g) := gList gBoxV g (n % 7 + 1); (⟨id, p, c, .highlight qs⟩, g)
  | 1 => let (qs, g) := gList gBoxV g (n % 3 + 1); (⟨id, p, c, .note t (.quads qs)⟩, g)
  | 2 => (⟨id, p, c, .note t (.point pt)⟩, g)
  | 3 => let (z, g) := gNatV g; let (rgb, g) := gRgb g; (⟨id, p, c, .freeText t pt z rgb⟩, g)
  | _ =>
    let (ss, g) := gList (fun g => let (k, g) := g.below (n + 2); gList gPtV g k) g (n % 4)
    let (w, g) := gNatV g; let (o, g) := g.below 101; let (rgb, g) := gRgb g
    (⟨id, p, c, .ink ss w o rgb⟩, g)

/-- `count` random marks sharing a budget of about `n` items (task 13.c3): each mark gets lists of
about `n / count` items, so the marks hold at most `3 * (n + count)` points in all. Before 13.c3
the `checked` response drew `n` marks with lists of about `n` items each — quadratic in `n`: with
`--long` (`n` up to `--long-bytes / 40`, about 10^5) one message wanted about 10^10 points and the
fuzz process grew past 13 GB while still generating it (the decoders never ran). -/
def gMarks (g : Rng) (n count : Nat) : List Shell.App.Marks.Mark × Rng :=
  gList (gMark · (n / max 1 count)) g count

/-- The list items of a mark: ink points, highlight or note quads, 1 for the others. -/
def markItems (m : Shell.App.Marks.Mark) : Nat :=
  match m.kind with
  | .ink ss .. => ss.foldl (· + ·.length) 0
  | .highlight qs => qs.length
  | .note _ (.quads qs) => qs.length
  | _ => 1

-- Task 13.c3: marks drawn with `gMarks` stay within their shared budget (an ink mark at most
-- `3 * (b + 1)` points for a budget `b`, any other at most 7 quads), many small or a few large.
#guard [(2003, 2003), (2003, 3), (2003, 1), (7, 50)].all fun (n, c) =>
  (List.range 6).all fun s =>
    let (ms, _) := gMarks ⟨s.toUInt64 * 7919 + 1⟩ n c
    ms.length == c && ms.foldl (· + markItems ·) 0 ≤ 3 * n + 7 * c

/-- A random marks store. -/
def gStore (g : Rng) (n : Nat) : Shell.App.Marks.Store × Rng :=
  let (ms, g) := gMarks g n n
  let (next, g) := gNatV g
  let (saved, g) := gIds g n
  let (base, g) := gMarks g n (n / 3)
  ({ marks := ms.toArray, nextId := next, saved, base }, g)

/-- A random rectangle (corners in order, as `Rect.ofCorners` makes them). -/
def gRect (g : Rng) : Core.Doc.Rect × Rng :=
  let (a, g) := gDec g; let (b, g) := gDec g; let (c, g) := gDec g; let (d, g) := gDec g
  (Core.Doc.Rect.ofCorners (a.getD ⟨0, 0⟩) (b.getD ⟨1, 0⟩) (c.getD ⟨-3, 2⟩) (d.getD ⟨7, 1⟩), g)

/-- Random document facts with lists of about `n` items. -/
def gFacts (g : Rng) (n : Nat) : DocFacts × Rng :=
  let (pages, g) := gList (fun g =>
    let (b, g) := gBoxV g; let (r, g) := g.below 4; let (l, g) := gStr g
    let (a, g) := gNatV g
    ((⟨b, r, l, a⟩ : PageFacts), g)) g n
  let (layout, g) := gOpt (fun g => g.pick #[Core.Doc.OpenSettings.PageLayout.singlePage,
    .oneColumn, .twoColumnLeft, .twoColumnRight, .twoPageRight] .singlePage) g
  let (mode, g) := gOpt (fun g => g.pick #[Core.Doc.OpenSettings.PageMode.useNone, .useOutlines,
    .useThumbs, .fullScreen, .useOC] .useNone) g
  let (dest, g) := gOpt (fun g =>
    let (nm, g) := gOpt gRaw g; let (r, g) := gRef g; let (p, g) := gOpt gNatV g
    let (a, g) := gDec g; let (k, g) := g.oneIn 2
    ((⟨nm, if k then .ref r.1 r.2 else .index (-(r.1 : Int)), p,
      if k then .xyz a none a else .fit⟩ : DestFacts), g)) g
  let (title, g) := gOpt gRaw g
  let (b1, g) := g.oneIn 2
  let (issues, g) := gList (fun g =>
    let (k, g) := g.below 5; let (s, g) := gStr g; let (r, g) := gRaw g
    ((match k with
      | 0 => .badValue s | 1 => .actionIgnored r | 2 => .destUnresolved r
      | 3 => .destNotInDocument | _ => .titleTooLong : Core.Doc.OpenSettings.Issue), g)) g (n % 4)
  let openSettings : OpenFacts :=
    { layout, mode, dest, title, issues,
      prefs := { hideToolbar := b1, direction := if b1 then .r2l else .l2r,
                 nonFullScreen := if b1 then .useThumbs else .useNone } }
  let (layers, g) := gOpt (fun g =>
    let (gs, g) := gList (fun g =>
      let (k, g) := gRef g; let (nm, g) := gRaw g; let (v, g) := g.oneIn 2
      ((⟨k, nm, v⟩ : GroupFacts), g)) g (n % 5)
    let (nm, g) := gRaw g
    let (on, g) := gList gRef g (n % 3)
    let (off, g) := gList gRef g (n % 3)
    let (order, g) := gList (fun g =>
      let (k, g) := g.oneIn 2; let (r, g) := gRef g; let (l, g) := gOpt gRaw g
      let (c, g) := g.below 4
      ((if k then .group r else .node l c : OrderItem), g)) g (n % 6)
    let (rb, g) := gList (fun g => gList gRef g 2) g (n % 3)
    let (locked, g) := gList gRef g (n % 2)
    let (bs, g) := g.pick #[Core.Doc.OptionalContent.BaseState.on, .off, .unchanged] .on
    ((⟨gs, nm, bs, on, off, order, rb, locked⟩ : LayersFacts), g)) g
  let (entries, g) := gList (fun g =>
    let (nm, g) := gStr g; let (fn, g) := gStr g; let (sz, g) := gOpt gNatV g
    let (st, g) := gOpt gRef g; let (p, g) := gOpt gNatV g; let (d, g) := gOpt gStr g
    let (pr, g) := gOpt (fun g => g.pick #[Core.Doc.Attachments.Problem.notEmbedded, .badEF,
      .notAStream] .badEF) g
    (({ name := nm, fileName := fn, size := sz, stream := st, page := p, desc := d,
        problem := pr } : Core.Doc.Attachments.Attachment), g)) g (n % 4)
  let (icons, g) := gList (fun g =>
    let (p, g) := gNatV g; let (r, g) := gRect g; let (e, g) := g.below 5
    ((⟨p, r, e⟩ : Core.Doc.Attachments.Icon), g)) g (n % 3)
  let (warn, g) := gNatV g
  let (trunc, g) := g.oneIn 2
  let (methods, g) := gOpt (fun g =>
    let ms := #[Core.Crypt.Method.identity, .rc4, .aesv2, .aesv3]
    let (a, g) := g.pick ms .rc4; let (b, g) := g.pick ms .aesv2; ((a, b), g)) g
  let (sk, g) := g.below 3
  let (sp, g) := gNatV g
  let (saved, g) := gList (fun g =>
    let (m, g) := gMark g (n / 16); let (r, g) := gOpt gRef g; let (pp, g) := gOpt gRef g
    let (c, g) := gStr g; let (ci, g) := gOpt gNatV g; let (d, g) := gStr g
    ((⟨m, r, pp, c, ci, d⟩ : SavedMark), g)) g (n % 5)
  let (marks, g) := gMarks g (n / 2) (n % 6)
  ({ pages, openSettings, layers,
     attachments := { entries, icons, warnings := warn, truncated := trunc }
     protection := { methods, sig := match sk with | 0 => .unsigned | 1 => .signed | _ => .certified sp }
     saved, marks }, g)

/-! ### Task 14.9: signature verdicts

A verdict holds four lists (changes, chain path, warnings, trailer changes); a `sigVerdicts`
answer of `count` verdicts gives each lists of about `n / count` items (`gVerdicts`), so the
answer holds `O(n)` items, never `n^2` (the shared-budget rule of task 13.c3). -/

/-- A random reason text, sometimes empty. -/
def gWhy (g : Rng) : String × Rng := gStr g

/-- A random verdict with lists of about `n` items each. -/
def gVerdict (g : Rng) (n : Nat) : WireVerdict × Rng :=
  let (field, g) := gOpt (fun g => let (s, g) := gStr g; (s.toUTF8, g)) g
  let (page, g) := gOpt gNatV g
  let (sf, g) := gOpt gStr g
  let (w, g) := gWhy g
  let (k, g) := g.below 7
  let (m, g) := gNatV g
  let (keys, g) := gList (fun g => g.pick #[Core.Sig.Coverage.TrailerKey.root, .encrypt, .info] .root)
    g (n % 4)
  let (cst, g) := g.pick #[Core.Sig.X509.ChainStatus.trusted, .untrusted, .expired, .incomplete,
    .unsupported] .trusted
  let (cso, g) := g.oneIn 3
  let summary : Core.Sig.Verify.Summary := match k with
    | 0 => .validWhole | 1 => .validChanged m | 2 => .validTrailer keys m | 3 => .validUnshown m
    | 4 => .invalid w | 5 => .notTrusted (if cso then none else some cst) w | _ => .unsupported w
  let (rk, g) := g.oneIn 3
  let (a, g) := gNatV g; let (b, g) := gNatV g; let (c, g) := gNatV g
  let (tag, g) := g.pick #["overlap", "prefix-not-strict", "gap-not-contents", ""] ""
  let byteRange : WireRange := if rk then .bad tag w else .ok a b c
  let (ck, g) := g.below 3
  let (changes, g) := gList (fun g =>
    let (o, g) := gNatV g
    let (x, g) := g.pick #[Core.Sig.Coverage.ChangeKind.added, .changed, .freed] .added
    ((o, x), g)) g n
  let coverage : WireCoverage := match ck with
    | 0 => .ok a b changes | 1 => .bad tag w | _ => .notChecked
  let (ks, g) := g.below 5
  let cms : Core.Sig.Verify.CmsStatus := match ks with
    | 0 => .ok | 1 => .invalid w | 2 => .unsupported w | _ => .notChecked
  let digest : Core.Sig.Verify.DigestStatus := match ks with
    | 0 => .ok | 1 => .inSignature | 2 => .mismatch | 3 => .unsupported w | _ => .notChecked
  let signature : Core.Sig.Verify.SignatureStatus := match ks with
    | 0 => .ok | 1 => .invalid w | 2 => .unsupported w | _ => .notChecked
  let ess : Core.Sig.Cms.EssCheck := match ks with
    | 0 => .absent | 1 => .ok | 2 => .mismatch w | _ => .unsupported w
  let keyMatch : Core.Sig.Verify.KeyMatch := match ks with
    | 0 => .same | 1 => .different | _ => .unknown w
  let (chain, g) := gOpt (fun g =>
    let (r, g) := gStr g
    let (path, g) := gList gStr g n
    ((⟨cst, r, path⟩ : WireChain), g)) g
  let (st, g) := gOpt (fun g => let (gen, g) := g.oneIn 2; let (t, g) := gStr g
    ((⟨gen, t⟩ : Core.Sig.Cms.SigningTime), g)) g
  let (dt, g) := gOpt (fun g => g.bytes (n % 24)) g
  let (signer, g) := gOpt gStr g
  let (name, g) := gOpt gStr g
  let (warnings, g) := gList (fun g =>
    let (k, g) := g.below 3; let (i, g) := gNatV g; let (b, g) := gNatV g
    ((match k with | 0 => .sha1Digest | 1 => .sha1Certificate i | _ => .weakRsaKey i b :
      Core.Sig.Verify.Warning), g)) g n
  let (trailer, g) := gList (fun g =>
    let (key, g) := g.pick #[Core.Sig.Coverage.TrailerKey.root, .encrypt, .info] .info
    let (a, g) := gStr g; let (b, g) := gStr g
    ((⟨key, a, b⟩ : WireTrailerChange), g)) g (n % 4)
  let (trailing, g) := gNatV g
  ({ fieldName := field, page, subFilter := sf, summary, byteRange, coverage, cms, digest,
     signature, ess, keyMatch, chain, revocation := .notChecked, signingTime := st,
     dictTime := dt, signer, signerName := name, warnings, trailerChanges := trailer,
     trailing }, g)

/-- `count` random verdicts sharing a budget of about `n` items: each verdict's lists hold about
`n / count` items. -/
def gVerdicts (g : Rng) (n count : Nat) : List WireVerdict × Rng :=
  gList (gVerdict · (n / max 1 count)) g count

/-- The list items of a verdict: changes, chain path, warnings, trailer changes. -/
def verdictItems (v : WireVerdict) : Nat :=
  (match v.coverage with | .ok _ _ ch => ch.length | _ => 0) +
  (match v.chain with | some c => c.path.length | none => 0) + v.warnings.length +
  v.trailerChanges.length

-- Task 14.9: verdicts drawn with `gVerdicts` stay within their shared budget (at most three lists
-- of `b` items and three trailer changes per verdict, for a budget `b`).
#guard [(2003, 2003), (2003, 3), (2003, 1), (7, 50)].all fun (n, c) =>
  (List.range 6).all fun s =>
    let (vs, _) := gVerdicts ⟨s.toUInt64 * 7919 + 1⟩ n c
    vs.length == c && vs.foldl (· + verdictItems ·) 0 ≤ 3 * n + 3 * c

/-- A random response with lists of about `n` items. -/
def gResponse (g : Rng) (n : Nat) : Response × Rng :=
  let (k, g) := g.below 17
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
  | 10 => let (f, g) := gFacts g n; (.docFacts f, g)
  | 11 => let (b, g) := g.bytes (n * 8); (.attachment b, g)
  | 12 =>
    let (u, g) := g.bytes (n * 16); let (w, g) := gIds g n; let (x, g) := gIds g n
    (.saveUpdate u w x, g)
  | 13 =>
    -- many small marks or a few large ones, about `n` items in all (task 13.c3)
    let (few, g) := g.oneIn 2
    let (ms, g) := gMarks g n (if few then n % 4 + 1 else n)
    (.checked ms, g)
  | 14 => let (u, g) := gOpt (fun g => g.bytes (n * 16)) g; (.preview u, g)
  | 15 =>
    -- many small verdicts or a few large ones, about `n` items in all (task 14.9)
    let (few, g) := g.oneIn 2
    let (vs, g) := gVerdicts g n (if few then n % 4 + 1 else n)
    (.sigVerdicts vs, g)
  | 16 => let (w, g) := gStr g; (.sigNotVerified w, g)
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
  let (k, g) := g.below 16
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
  | 9 => (.viewLinks p, g)
  | 10 => (.docFacts, g)
  | 11 => let (i, g) := gNatV g; (.attachment i, g)
  | 12 =>
    let (s, g) := gStore g (n % 16); let (d, g) := gStr g; let (v, g) := g.bytes (n % 80)
    (.saveBuild s d v, g)
  | 13 =>
    let (b, g) := g.bytes n; let (s, g) := gStore g (n % 16)
    let (w, g) := gIds g (n % 16); let (x, g) := gIds g (n % 16)
    (.strictCheck b s w x, g)
  | 14 => let (s, g) := gStore g (n % 16); let (d, g) := gStr g; (.preview s d, g)
  | _ =>
    -- task 14.9: anchors sharing a budget of about `n` bytes
    let (count, g) := g.below (n % 9 + 1)
    let (as, g) := gList (fun g => g.bytes (n / max 1 count)) g count
    let (t, g) := gNat g
    let (neg, g) := g.oneIn 2
    (.verifySigs as (if neg then -(t : Int) else t), g)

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
  maxRssMiB := 1024
  load cfg _ := do
    IO.println s!"fuzz: [worker] generated messages (no seed files)"
    return genCase cfg

end SafePdf.Fuzz.Worker
