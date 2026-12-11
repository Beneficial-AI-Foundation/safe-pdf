import SafePdf.Core.Limits
import SafePdf.Core.Object
import SafePdf.Core.Doc.Nav
import SafePdf.Core.Raster.Geom
import SafePdf.Core.Doc.OptionalContent
import SafePdf.Core.Doc.OpenSettings
import SafePdf.Core.Doc.Attachments
import SafePdf.Core.Crypt
import SafePdf.Shell.App.Marks
import SafePdf.Api

/-!
# Document worker protocol (task 12.2a; Plan.md §6 Phase 12 "Restricted, stoppable document worker")

The wire format between the viewer (client) and the document worker
(`SafePdf.Shell.Worker.Main`, a separate process that receives the document **bytes**, never a
path, and answers over stdin/stdout). Pure, `IO`-free and Tk-free, so that the client side
(the GUI, task 12.2c) and the worker share one definition, and the theorems below hold for
both directions.

**Frames.** Every message is one frame: a 4-byte big-endian payload length, then the payload.
The payload is the message: one tag byte, then its fields. Fields are encoded by small
`Codec`s: LEB128 numbers (at most `maxNatBytes` = 20 bytes, so numbers below `2^140`),
zigzag integers, rationals as numerator and denominator, length-prefixed byte strings and
UTF-8 strings, Booleans as 0/1, options and tagged unions with a tag byte, lists with a count.

**Caps** come from `Limits`: a request payload is at most `requestCap` (`maxInputBytes` + 64,
the document of an `openDoc`), a response payload at most `responseCap` (a
`maxPageSide`² RGBA image plus 1 MiB). A header above the cap is an error before any payload
byte is read (`decodeFrame_tooLong`); a list count above the bytes left is rejected before any
item is decoded; a number longer than 20 bytes is rejected. Every decoder is total and
structurally bounded by the frame: malformed input gives a `DecodeError`, never a crash.

**Theorems** (standard axioms only):
* `Codec.rt` (every codec), `decodeBody_rt`, `request_roundtrip`, `response_roundtrip`:
  `decode (encode m) = .ok m` for every valid message (numbers below `2^140`);
* `decodeFrame_at`, `decodeFrame_encodeFrame`, `request_frame_roundtrip`,
  `response_frame_roundtrip`: framed round trip (within the cap), at any position of a buffer;
* `decodeStream_encodeFrames`, `request_stream`, `response_stream`: a stream of encoded
  messages decodes back to the list;
* `decodeFrame_prefix`, `request_prefix`, `response_prefix`: a strict prefix of a frame is
  `incomplete`, never a complete message;
* `decodeFrame_tooLong`, `decodeFrame_next_le`, `frame_bounded`: bounded message sizes;
* task 12.2d: the requests `render` (now with a layers state), `pageIndex` (the viewer's
  selection/search index: cells with text, separator, page-space box and line; line
  directions; hidden flags) and `viewLinks` (the viewer's links, `Action`), and their
  responses, are covered by the same round-trip and framing theorems (their codecs carry
  `rt`); the startup configuration (`StartConfig`, command-line flags) carries the limits as
  hexadecimal `limitsC` bytes: `hexDec_hexEnc`, `limitsOfHex_limitsHex` (round trip);
* task 13.4d: the `image` response carries a `complete` flag (false: the render work allowance
  was spent and the bytes are a partial page); it is one more `bool` field of the same codec, so
  the same round-trip, framing and cap theorems cover it (`image_roundtrip`,
  `image_frame_roundtrip`);
* task 13.13a: the requests `docFacts` (tag 11) and `attachment i` (tag 12), answered by
  `docFacts` (tag 11: `DocFacts` — pages, open settings, layers, attachments list, protection,
  saved-marks scan and marks) and `attachment` (tag 12: the decoded bytes):
  `docFacts_request_roundtrip`, `attachment_request_roundtrip`, `facts_request_frame_roundtrip`,
  `facts_request_stream` (requests always fit `requestCap`); `docFacts_roundtrip`,
  `docFacts_frame_roundtrip`, `docFacts_prefix`, `attachment_roundtrip`,
  `attachment_frame_roundtrip`, `attachment_prefix`, `facts_stream`; size caps:
  `attachment_fits` (bytes within the attachments cap `maxDecodedStreamBytes` make a valid
  answer within `responseCap`; `default_attachments_fit`), `frameResponse_fits` (an answer within
  the cap is sent as it is; facts above it become a `responseTooLarge` error); the wire forms come
  back to the core values: `OpenFacts.toSettings_ofSettings`, `LayersFacts.toConfig_ofConfig`
  (`unflatten_flatten`). The 30,000-page tree (`Tests/adversarial/page-tree-kids.pdf`) answers in
  438,920 bytes (about 15 bytes a page), far below the cap (1 GiB + 1 MiB by default), so there
  is no paged variant.
* task 13.13b: the requests `saveBuild store date ivSeed` (tag 13), `strictCheck bytes store
  written gone` (tag 14; needs no open document, meant for a fresh worker) and `preview store
  date` (tag 15), answered by `saveUpdate update written gone` (tag 13: only the bytes after
  the original ones — the GUI assembles `bytes ++ update` — and the plan's written and deleted
  ids, which `strictCheck` takes back), `checked marks` (tag 14: the marks read back) and
  `preview (Option update)` (tag 15); the store travels as it is (`store`). Round trips
  `saveBuild_request_roundtrip`, `strictCheck_request_roundtrip`, `preview_request_roundtrip`,
  their `_frame_roundtrip`s, `strictCheck_request_prefix`, `save_request_stream`,
  `frameRequest_fits`; `saveUpdate_roundtrip`, `saveUpdate_frame_roundtrip`, `saveUpdate_prefix`,
  `checked_*`, `preview_roundtrip`, `preview_frame_roundtrip`, `preview_prefix`, `save_stream`;
  size caps `saveUpdate_fits` (an update within `maxInputBytes` with valid id lists fits
  `responseCap`, `ids_size_le`; `default_saveUpdate_room`: the defaults leave room for 50,000
  ids) and `preview_fits`. A request above `requestCap` (a `strictCheck` of a file near
  `maxInputBytes` with a large store) is not sent (`frameRequest` gives `none`).
* task 13.59: `PageFacts` carries the page's `/Annots` count (`annots`, as the writer's cap
  check counts the original list, rule A16); one more `nat` of the page codec, so every
  `docFacts` theorem above covers it; `pageFacts_rt`, `pageFacts_size`, `pageFacts_valid`,
  `pageFacts_annots_size_le` (at most 20 bytes a page). `DocFacts.othersOn` (count minus the
  scanned entries of ours and their popups) is what both shells' add-time cap check takes.
  **No protocol version:** the protocol carries none — the worker executable is built with the
  GUI from the same tree and found next to it; a frame of the earlier layout is not guaranteed
  to be refused (its page items read one number too many), so mixed builds are unsupported.
  Fuzz finding (the `worker` target, seed 20260101, iteration 933): a decoded `Decimal` with a
  huge scale aborted the decoding process in the `rect` decoder's `Doc.numLe` (`10 ^ scale`,
  "Nat.pow exponent is too big") — a worker answer could stop the GUI; `decimal` now refuses a
  scale above `maxDecimalScale` (`guarded`, whose round trip covers every valid value).
* task 14.9: the request `verifySigs anchors now` (tag 16: trust anchors as DER byte strings and
  the time in Unix seconds, both chosen by the GUI — the worker reads no store, environment or
  clock), answered by `sigVerdicts` (tag 16: one `WireVerdict` per signature field, the pure
  projection `WireVerdict.ofVerdict` of `Api.verifySignatures`'s `SigVerdict`; the chain path as
  display subjects, never certificates) or `sigNotVerified why` (tag 17: the file does not open
  strictly, no verdict; the shells show "not verified"). Anchors are bounded by count and total
  size (`Limits.maxSigAnchors`, `maxSigAnchorBytes`, `anchorsOk`; the `Limits` codec has 41
  fields). Round trips `verifySigs_request_roundtrip`, `sigVerdicts_roundtrip`,
  `sigNotVerified_roundtrip`, their `_frame_roundtrip`s and `_prefix`es, `sig_request_stream`,
  `sig_stream`; size caps `verifySigs_request_fits` (anchors within the limits make a request
  within `requestCap`; `default_verifySigs_room`) and `sigNotVerified_fits`; "not verified" never
  decodes as a verdict list (`sigNotVerified_ne`); the wire texts are the core's
  (`WireVerdict.ofVerdict_headline`, `ofVerdict_notes`, …) and a valid wire verdict shows every
  check passed (`WireVerdict.ofVerdict_valid`).

The proofs track one invariant, `At bs p e` (the bytes `e` occur in `bs` at `p`); every
combinator (`pair`, `iso`, `sigma`, `list`, …) carries its round trip, so a message type's
round trip is the combinator's field.
-/

namespace SafePdf.Shell.Worker.Protocol

open SafePdf SafePdf.Core

/-- Why a byte string does not decode. -/
inductive DecodeError where
  /-- The input ends inside a field starting at `pos`. -/
  | truncated (pos : Nat)
  /-- Unknown tag `tag` before position `pos`. -/
  | badTag (pos : Nat) (tag : Nat)
  /-- An out-of-range value at `pos` (over-long number, zero denominator, bad UTF-8, a list
  count above the bytes left, a Boolean other than 0/1). -/
  | badValue (pos : Nat)
  /-- A frame header announces `len` bytes, above the cap `cap`. -/
  | tooLong (len cap : Nat)
  /-- The message ends at `pos`, before the end of its frame. -/
  | trailing (pos : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A decoder: bytes and a start position to a value and the position after it. -/
abbrev Dec (α : Type) := ByteArray → Nat → Except DecodeError (α × Nat)

/-- `e` occurs in `bs` at position `p` (the invariant of every round-trip proof). -/
def At (bs : ByteArray) (p : Nat) (e : ByteArray) : Prop :=
  p ≤ bs.size ∧ ∃ r, bs.data.toList.drop p = e.data.toList ++ r

/-- A byte array's size is its byte list's length. -/
theorem size_eq_length (b : ByteArray) : b.size = b.data.toList.length := by
  simp [ByteArray.size_data]

/-- Splitting an occurrence of `a ++ b`. -/
theorem At.append {bs : ByteArray} {p : Nat} {a b : ByteArray} (h : At bs p (a ++ b)) :
    At bs p a ∧ At bs (p + a.size) b := by
  obtain ⟨hp, r, hr⟩ := h
  have hp' := hp
  rw [size_eq_length bs] at hp'
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc] at hr
  have hl := congrArg List.length hr
  simp only [List.length_drop, List.length_append] at hl
  refine ⟨⟨hp, _, hr⟩, ⟨?_, r, ?_⟩⟩
  · rw [size_eq_length bs, size_eq_length a]; omega
  · rw [← List.drop_drop, hr, size_eq_length, List.drop_left]

/-- An occurring single byte is the byte at `p`. -/
theorem At.byte {bs : ByteArray} {p : Nat} {b : UInt8} (h : At bs p ⟨#[b]⟩) :
    ∃ hp : p < bs.size, bs[p] = b := by
  obtain ⟨_, r, hr⟩ := h
  have h1 : bs.data.toList[p]? = some b := by
    rw [← List.head?_drop, hr]; rfl
  rw [Array.getElem?_toList] at h1
  have hp : p < bs.size := by
    rw [← ByteArray.size_data]
    exact (Array.getElem?_eq_some_iff.mp h1).1
  refine ⟨hp, ?_⟩
  have : bs[p]? = some b := h1
  rw [getElem?_pos bs p hp] at this
  exact Option.some.inj this

/-- An occurrence lies inside the buffer. -/
theorem At.le {bs : ByteArray} {p : Nat} {e : ByteArray} (h : At bs p e) :
    p + e.size ≤ bs.size := by
  obtain ⟨hp, r, hr⟩ := h
  have := congrArg List.length hr
  rw [size_eq_length bs] at hp
  simp only [List.length_drop, List.length_append] at this
  rw [size_eq_length bs, size_eq_length e]
  omega

/-- Extracting an occurrence gives it back. -/
theorem At.extract {bs : ByteArray} {p : Nat} {e : ByteArray} (h : At bs p e) :
    bs.extract p (p + e.size) = e := by
  obtain ⟨_, r, hr⟩ := h
  apply ByteArray.ext
  apply Array.ext'
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, hr,
    Nat.add_sub_cancel_left, size_eq_length, List.take_left]

/-- `e` occurs in `a ++ e ++ c` right after `a`. -/
theorem At.ofAppend (a e c : ByteArray) : At (a ++ e ++ c) a.size e :=
  ⟨by simp [ByteArray.size_append]; omega, c.data.toList, by
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc,
      size_eq_length]
    exact List.drop_left⟩

/-- Bytes of an occurrence, by index. -/
theorem At.getElem? {bs : ByteArray} {p : Nat} {e : ByteArray} (h : At bs p e) {i : Nat}
    (hi : i < e.size) : bs[p + i]? = e[i]? := by
  obtain ⟨_, r, hr⟩ := h
  have h1 : (bs.data.toList.drop p)[i]? = (e.data.toList ++ r)[i]? := by rw [hr]
  rw [List.getElem?_drop, List.getElem?_append_left (by rw [← size_eq_length]; exact hi),
    Array.getElem?_toList, Array.getElem?_toList] at h1
  exact h1

/-- **A codec**: an encoder, a decoder, a validity check (numbers in range) and the proof
that the decoder reads back every valid value wherever its encoding occurs. -/
structure Codec (α : Type) where
  /-- Encoder. -/
  enc : α → ByteArray
  /-- Decoder. -/
  dec : Dec α
  /-- Encodable values (numbers below `2^140`). -/
  valid : α → Bool
  /-- **Round trip**: a valid value decodes from any occurrence of its encoding. -/
  rt : ∀ x bs p, valid x = true → At bs p (enc x) → dec bs p = .ok (x, p + (enc x).size)

namespace Codec

/-- One byte. -/
def u8 : Codec UInt8 where
  enc b := ⟨#[b]⟩
  dec bs p := if h : p < bs.size then .ok (bs[p], p + 1) else .error (.truncated p)
  valid _ := true
  rt x bs p _ h := by
    obtain ⟨hp, hb⟩ := h.byte
    simp [hp, hb] <;> rfl

/-- Nothing (zero bytes). -/
def unit : Codec Unit where
  enc _ := .empty
  dec _ p := .ok ((), p)
  valid _ := true
  rt _ _ _ _ _ := by simp

/-- Two values one after the other. -/
def pair {α β : Type} (ca : Codec α) (cb : Codec β) : Codec (α × β) where
  enc x := ca.enc x.1 ++ cb.enc x.2
  dec bs p := match ca.dec bs p with
    | .error e => .error e
    | .ok (a, q) => match cb.dec bs q with
      | .error e => .error e
      | .ok (b, r) => .ok ((a, b), r)
  valid x := ca.valid x.1 && cb.valid x.2
  rt x bs p hv h := by
    obtain ⟨h1, h2⟩ := h.append
    simp only [Bool.and_eq_true] at hv
    simp only [ca.rt _ _ _ hv.1 h1, cb.rt _ _ _ hv.2 h2]
    simp [ByteArray.size_append, Nat.add_assoc]

/-- A codec through an encoding `f` and a partial inverse `g` (`none`: `badValue`). -/
def partialIso {α β : Type} (c : Codec β) (f : α → β) (g : β → Option α)
    (hg : ∀ a, g (f a) = some a) : Codec α where
  enc a := c.enc (f a)
  dec bs p := match c.dec bs p with
    | .error e => .error e
    | .ok (b, q) => match g b with
      | some a => .ok (a, q)
      | none => .error (.badValue p)
  valid a := c.valid (f a)
  rt a bs p hv h := by
    rw [c.rt _ _ _ hv h]
    simp [hg]

/-- A codec restricted to the values satisfying `p` (task 13.59): a decoded value outside is
`badValue`, and only values satisfying `p` are valid. -/
def guarded {α : Type} (c : Codec α) (p : α → Bool) : Codec α where
  enc := c.enc
  dec bs q := match c.dec bs q with
    | .error e => .error e
    | .ok (a, r) => if p a then .ok (a, r) else .error (.badValue q)
  valid a := c.valid a && p a
  rt a bs q hv h := by
    simp only [Bool.and_eq_true] at hv
    rw [c.rt _ _ _ hv.1 h]
    simp [hv.2]

/-- A codec through `f` with a left inverse `g` (`g ∘ f = id`). -/
def iso {α β : Type} (c : Codec β) (f : α → β) (g : β → α) (hg : ∀ a, g (f a) = a) : Codec α :=
  partialIso c f (fun b => some (g b)) (fun a => by simp [hg])

/-- LEB128. -/
def encNat (n : Nat) : ByteArray :=
  if n < 128 then ⟨#[n.toUInt8]⟩ else ⟨#[(n % 128 + 128).toUInt8]⟩ ++ encNat (n / 128)
termination_by n
decreasing_by omega

/-- At most this many LEB128 bytes per number (numbers below `2^140`), so decoding a number costs at most 20 steps. -/
def maxNatBytes : Nat := 20

/-- Decode LEB128 with at most `fuel` bytes. -/
def decNatAux : Nat → ByteArray → Nat → Except DecodeError (Nat × Nat)
  | 0, _, p => .error (.badValue p)
  | fuel + 1, bs, p =>
    if h : p < bs.size then
      let b := bs[p]
      if b < 128 then .ok (b.toNat, p + 1)
      else match decNatAux fuel bs (p + 1) with
        | .error e => .error e
        | .ok (n, q) => .ok (b.toNat - 128 + 128 * n, q)
    else .error (.truncated p)

/-- `Nat.toUInt8` is exact below 256. -/
theorem toUInt8_toNat {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, UInt8.toNat_ofNat']; omega

/-- LEB128 round trip. -/
theorem decNatAux_rt : ∀ (fuel n : Nat) (bs : ByteArray) (p : Nat), n < 2 ^ (7 * (fuel + 1)) →
    At bs p (encNat n) → decNatAux (fuel + 1) bs p = .ok (n, p + (encNat n).size)
  | fuel, n, bs, p, hn, h => by
    rw [encNat] at h ⊢
    by_cases h128 : n < 128
    · simp only [h128, ite_true] at h ⊢
      obtain ⟨hp, hb⟩ := h.byte
      have hlt : n.toUInt8 < 128 := by
        rw [UInt8.lt_iff_toNat_lt, toUInt8_toNat (by omega)]; simpa using h128
      simp [decNatAux, hp, hb, hlt, toUInt8_toNat (show n < 256 by omega)] <;> rfl
    · simp only [h128, ite_false] at h ⊢
      obtain ⟨h1, h2⟩ := h.append
      obtain ⟨hp, hb⟩ := h1.byte
      have hsz : (⟨#[(n % 128 + 128).toUInt8]⟩ : ByteArray).size = 1 := rfl
      rw [hsz] at h2
      have hlt : ¬ (n % 128 + 128).toUInt8 < 128 := by
        rw [UInt8.lt_iff_toNat_lt, toUInt8_toNat (by omega)]; simp
      cases fuel with
      | zero => simp at hn <;> omega
      | succ fuel =>
      have hn' : n / 128 < 2 ^ (7 * (fuel + 1)) := by
        have : 2 ^ (7 * (fuel + 1 + 1)) = 2 ^ (7 * (fuel + 1)) * 128 := by
          rw [show 7 * (fuel + 1 + 1) = 7 * (fuel + 1) + 7 by omega, Nat.pow_add]
        rw [this] at hn
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn
      have ih := decNatAux_rt fuel (n / 128) bs (p + 1) hn' h2
      rw [decNatAux]
      simp only [hp, ↓reduceDIte, hb, hlt, ite_false, ih]
      rw [toUInt8_toNat (by omega), ByteArray.size_append, hsz]
      simp only [Except.ok.injEq, Prod.mk.injEq]
      omega

/-- A natural number below `2^140`, LEB128. -/
def nat : Codec Nat where
  enc := encNat
  dec := decNatAux maxNatBytes
  valid n := decide (n < 2 ^ (7 * maxNatBytes))
  rt n bs p hv h := decNatAux_rt (maxNatBytes - 1) n bs p (by
    have : maxNatBytes - 1 + 1 = maxNatBytes := rfl
    rw [this]; simpa using hv) h


/-- A byte string: its length, then the bytes (copied out with `extract`). -/
def bytes : Codec ByteArray where
  enc b := encNat b.size ++ b
  dec bs p := match nat.dec bs p with
    | .error e => .error e
    | .ok (n, q) => if q + n ≤ bs.size then .ok (bs.extract q (q + n), q + n)
      else .error (.truncated q)
  valid b := nat.valid b.size
  rt b bs p hv h := by
    obtain ⟨h1, h2⟩ := h.append
    have hn := nat.rt _ _ _ hv h1
    simp only [nat] at hn
    simp only [nat, hn, h2.le, ↓reduceIte]
    rw [h2.extract, ByteArray.size_append, Nat.add_assoc]

/-- No value: decoding reports the unknown tag `t`. -/
def reject (t : Nat) : Codec Empty where
  enc x := x.elim
  dec _ p := .error (.badTag p t)
  valid x := x.elim
  rt x := x.elim

/-- A tagged union: one tag byte `t`, then the payload in codec `cs t`. -/
def sigma {β : Nat → Type} (cs : (t : Nat) → Codec (β t)) : Codec ((t : Nat) × β t) where
  enc x := ⟨#[x.1.toUInt8]⟩ ++ (cs x.1).enc x.2
  dec bs p := if h : p < bs.size then
      ((cs bs[p].toNat).dec bs (p + 1)).map fun yq => (⟨bs[p].toNat, yq.1⟩, yq.2)
    else .error (.truncated p)
  valid x := decide (x.1 < 256) && (cs x.1).valid x.2
  rt x bs p hv h := by
    obtain ⟨t, y⟩ := x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨h1, h2⟩ := h.append
    obtain ⟨hp, hb⟩ := h1.byte
    have ht : bs[p].toNat = t := by rw [hb]; exact toUInt8_toNat hv.1
    have hsz : (⟨#[t.toUInt8]⟩ : ByteArray).size = 1 := rfl
    rw [hsz] at h2
    simp only [hp, ↓reduceDIte]
    generalize bs[p].toNat = t' at ht ⊢
    subst ht
    rw [(cs t').rt _ _ _ hv.2 h2]
    simp only [Except.map, ByteArray.size_append, hsz, Except.ok.injEq, Prod.mk.injEq, true_and]
    omega

/-- A Boolean as one byte 0/1 (other bytes: `badValue`). -/
def bool : Codec Bool :=
  partialIso u8 (fun b => if b then 1 else 0)
    (fun x => if x = 0 then some false else if x = 1 then some true else none)
    (fun b => by cases b <;> decide)

/-- Zigzag mapping of integers to naturals (0, -1, 1, -2, … ↦ 0, 1, 2, 3, …). -/
def zigzag (i : Int) : Nat := if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1

/-- The inverse of `zigzag`. -/
def unzigzag (n : Nat) : Int := if n % 2 = 0 then ((n / 2 : Nat) : Int) else -(((n + 1) / 2 : Nat) : Int)

/-- `unzigzag` inverts `zigzag`. -/
theorem unzigzag_zigzag (i : Int) : unzigzag (zigzag i) = i := by
  unfold zigzag unzigzag
  split <;> split <;> omega

/-- An integer, zigzag then LEB128. -/
def int : Codec Int := iso nat zigzag unzigzag unzigzag_zigzag

/-- A rational as numerator and denominator; a zero denominator is `badValue` (the result is normalised by `mkRat`). -/
def rat : Codec Rat :=
  partialIso (pair int nat) (fun q => (q.num, q.den))
    (fun x => if x.2 = 0 then none else some (mkRat x.1 x.2))
    (fun q => by simp [q.den_nz, Rat.mkRat_self])

/-- A string as UTF-8 bytes; invalid UTF-8 is `badValue`. -/
def string : Codec String :=
  partialIso bytes String.toUTF8 String.fromUTF8?
    (fun s => by
      have h : s.toByteArray.IsValidUTF8 := s.isValidUTF8
      simp [String.fromUTF8?, h])

/-- The payload types of `option`. -/
def OptionP (α : Type) : Nat → Type
  | 0 => Unit
  | 1 => α
  | _ => Empty

/-- The payload codecs of `option`. -/
def optionCs {α : Type} (c : Codec α) : (t : Nat) → Codec (OptionP α t)
  | 0 => unit
  | 1 => c
  | t + 2 => reject (t + 2)

/-- An optional value: tag 0 (none) or 1 then the value. -/
def option {α : Type} (c : Codec α) : Codec (Option α) :=
  iso (sigma (optionCs c))
    (fun | none => ⟨0, ()⟩ | some a => ⟨1, a⟩)
    (fun | ⟨0, _⟩ => none | ⟨1, a⟩ => some a | ⟨_ + 2, e⟩ => e.elim)
    (fun o => by cases o <;> rfl)

/-- The items of a list, one after the other (the specification of `encList`). -/
def encItems {α : Type} (c : Codec α) : List α → ByteArray
  | [] => .empty
  | x :: xs => c.enc x ++ encItems c xs

/-- The fast item encoder (`foldl`) is the specification. -/
theorem foldl_encItems {α : Type} (c : Codec α) (xs : List α) (init : ByteArray) :
    xs.foldl (fun acc x => acc ++ c.enc x) init = init ++ encItems c xs := by
  induction xs generalizing init with
  | nil => simp [encItems]
  | cons x xs ih => rw [List.foldl_cons, ih, encItems, ByteArray.append_assoc]

/-- Decode `n` items, accumulating them in reverse. -/
def decItems {α : Type} (c : Codec α) : Nat → ByteArray → Nat → List α →
    Except DecodeError (List α × Nat)
  | 0, _, p, acc => .ok (acc.reverse, p)
  | n + 1, bs, p, acc =>
    match c.dec bs p with
    | .error e => .error e
    | .ok (x, q) => decItems c n bs q (x :: acc)

/-- Items round trip. -/
theorem decItems_rt {α : Type} (c : Codec α) (bs : ByteArray) :
    ∀ (xs acc : List α) (p : Nat), xs.all c.valid = true → At bs p (encItems c xs) →
      decItems c xs.length bs p acc = .ok (acc.reverse ++ xs, p + (encItems c xs).size)
  | [], acc, p, _, _ => by simp [decItems, encItems]
  | x :: xs, acc, p, hv, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    rw [encItems] at h ⊢
    obtain ⟨h1, h2⟩ := h.append
    simp only [List.length_cons, decItems, c.rt _ _ _ hv.1 h1]
    rw [decItems_rt c bs xs (x :: acc) _ hv.2 h2]
    simp [ByteArray.size_append, Nat.add_assoc]

/-- Non-empty items: no more items than bytes. -/
theorem length_le_encItems {α : Type} (c : Codec α) (hne : ∀ x, 0 < (c.enc x).size) :
    ∀ xs : List α, xs.length ≤ (encItems c xs).size
  | [] => by simp
  | x :: xs => by
    have := hne x
    have := length_le_encItems c hne xs
    simp only [List.length_cons, encItems, ByteArray.size_append]
    omega

/-- A list: its length, then its items. Items must encode to at least one byte (`hne`), so
that a count larger than the bytes left is rejected before any item is decoded. -/
def list {α : Type} (c : Codec α) (hne : ∀ x, 0 < (c.enc x).size) : Codec (List α) where
  enc xs := xs.foldl (fun acc x => acc ++ c.enc x) (encNat xs.length)
  dec bs p := match nat.dec bs p with
    | .error e => .error e
    | .ok (n, q) => if n ≤ bs.size - q then decItems c n bs q [] else .error (.badValue p)
  valid xs := nat.valid xs.length && xs.all c.valid
  rt xs bs p hv h := by
    simp only [Bool.and_eq_true] at hv
    rw [foldl_encItems] at h ⊢
    obtain ⟨h1, h2⟩ := h.append
    have hn := nat.rt _ _ _ hv.1 h1
    have hle := h2.le
    have hl := length_le_encItems c hne xs
    simp only [nat] at hn
    have hc : xs.length ≤ bs.size - (p + (encNat xs.length).size) := by omega
    simp only [nat, hn, hc, ↓reduceIte]
    rw [decItems_rt c bs xs [] _ hv.2 h2]
    simp [ByteArray.size_append, Nat.add_assoc]

/-- A one-byte array has size 1. -/
@[simp] theorem size_single (b : UInt8) : (⟨#[b]⟩ : ByteArray).size = 1 := rfl

/-- Bytes encode non-empty. -/
theorem u8_ne (x : UInt8) : 0 < (u8.enc x).size := by simp [u8]

/-- Numbers encode non-empty. -/
theorem nat_ne (n : Nat) : 0 < (nat.enc n).size := by
  simp only [nat]; rw [encNat]; split
  · simp
  · simp [ByteArray.size_append]; omega

/-- Tagged values encode non-empty (the tag). -/
theorem sigma_ne {β : Nat → Type} (cs : (t : Nat) → Codec (β t)) (x : (t : Nat) × β t) :
    0 < ((sigma cs).enc x).size := by
  simp [sigma, ByteArray.size_append, size_single]; omega

/-- A pair is non-empty when its first component is. -/
theorem pair_ne_left {α β : Type} (ca : Codec α) (cb : Codec β) (h : ∀ x, 0 < (ca.enc x).size)
    (x : α × β) : 0 < ((pair ca cb).enc x).size := by
  have := h x.1
  simp only [pair, ByteArray.size_append]; omega

/-- `partialIso` keeps non-emptiness. -/
theorem partialIso_ne {α β : Type} (c : Codec β) (f : α → β) (g : β → Option α) (hg)
    (h : ∀ x, 0 < (c.enc x).size) (x : α) : 0 < ((partialIso c f g hg).enc x).size := h (f x)

/-- `iso` keeps non-emptiness. -/
theorem iso_ne {α β : Type} (c : Codec β) (f : α → β) (g : β → α) (hg)
    (h : ∀ x, 0 < (c.enc x).size) (x : α) : 0 < ((iso c f g hg).enc x).size := h (f x)

end Codec

/-! ## Frames -/

/-- The 4-byte big-endian length header of a frame (`len < 2^32`). -/
def header (len : Nat) : ByteArray :=
  ⟨#[(len / 16777216 % 256).toUInt8, (len / 65536 % 256).toUInt8, (len / 256 % 256).toUInt8,
    (len % 256).toUInt8]⟩

/-- The length in the 4-byte header at `p`, `none` when fewer than 4 bytes are left. -/
def readHeader (bs : ByteArray) (p : Nat) : Option Nat :=
  if h : p + 4 ≤ bs.size then
    some (bs[p].toNat * 16777216 + bs[p + 1].toNat * 65536 + bs[p + 2].toNat * 256 +
      bs[p + 3].toNat)
  else none

/-- A frame: the header, then the message. -/
def encodeFrame {α : Type} (c : Codec α) (m : α) : ByteArray :=
  let body := c.enc m
  header body.size ++ body

/-- The result of decoding one frame from a buffer. -/
inductive Frame (α : Type) where
  /-- A complete message; the next frame starts at `next`. -/
  | ok (m : α) (next : Nat)
  /-- The buffer ends inside the frame (more bytes may complete it). -/
  | incomplete
  /-- The frame is malformed or longer than the cap. -/
  | error (e : DecodeError)

/-- Decode a whole message body: the codec must consume every byte. -/
def decodeBody {α : Type} (c : Codec α) (body : ByteArray) : Except DecodeError α :=
  match c.dec body 0 with
  | .error e => .error e
  | .ok (m, q) => if q = body.size then .ok m else .error (.trailing q)

/-- Decode the frame at `p` with a payload cap of `cap` bytes. -/
def decodeFrame {α : Type} (c : Codec α) (cap : Nat) (bs : ByteArray) (p : Nat) : Frame α :=
  match readHeader bs p with
  | none => .incomplete
  | some len =>
    if cap < len then .error (.tooLong len cap)
    else if bs.size < p + 4 + len then .incomplete
    else match decodeBody c (bs.extract (p + 4) (p + 4 + len)) with
      | .ok m => .ok m (p + 4 + len)
      | .error e => .error e

/-- **Round trip**: a valid message decodes from its encoding. -/
theorem decodeBody_rt {α : Type} (c : Codec α) (m : α) (hv : c.valid m = true) :
    decodeBody c (c.enc m) = .ok m := by
  have h : At (c.enc m) 0 (c.enc m) := ⟨Nat.zero_le _, [], by simp⟩
  simp [decodeBody, c.rt _ _ _ hv h]

/-- Bytes of an occurrence, by index (with bounds). -/
theorem At.getElem {bs : ByteArray} {p : Nat} {e : ByteArray} (h : At bs p e) (i : Nat)
    (hi : i < e.size) (hb : p + i < bs.size) : bs[p + i] = e[i] := by
  have := At.getElem? h hi
  rw [getElem?_pos bs _ hb, getElem?_pos e _ hi] at this
  exact Option.some.inj this

/-- The header of a length below `2^32` reads back. -/
theorem readHeader_at {bs : ByteArray} {p len : Nat} (hl : len < 2 ^ 32)
    (h : At bs p (header len)) : readHeader bs p = some len := by
  have hle := h.le
  have hs : (header len).size = 4 := rfl
  rw [hs] at hle
  simp only [readHeader, hle, ↓reduceDIte, Option.some.injEq]
  have e0 := At.getElem h 0 (by rw [hs]; decide) (by omega)
  have e1 := At.getElem h 1 (by rw [hs]; decide) (by omega)
  have e2 := At.getElem h 2 (by rw [hs]; decide) (by omega)
  have e3 := At.getElem h 3 (by rw [hs]; decide) (by omega)
  simp only [Nat.add_zero] at e0
  rw [e0, e1, e2, e3]
  simp only [header, ByteArray.getElem_eq_getElem_data, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [Codec.toUInt8_toNat (by omega), Codec.toUInt8_toNat (by omega), Codec.toUInt8_toNat (by omega),
    Codec.toUInt8_toNat (by omega)]
  omega

/-- A header is 4 bytes. -/
theorem size_header (len : Nat) : (header len).size = 4 := rfl

/-- **Framed round trip at any position**: a frame occurring at `p` decodes to its message, and the next frame starts right after it. -/
theorem decodeFrame_at {α : Type} (c : Codec α) {cap : Nat} {m : α} {bs : ByteArray} {p : Nat}
    (hv : c.valid m = true) (hcap : (c.enc m).size ≤ cap) (hcap32 : cap < 2 ^ 32)
    (h : At bs p (encodeFrame c m)) :
    decodeFrame c cap bs p = .ok m (p + (encodeFrame c m).size) := by
  simp only [encodeFrame] at h ⊢
  obtain ⟨h1, h2⟩ := h.append
  rw [size_header] at h2
  have hle := h2.le
  have hn : ¬ bs.size < p + 4 + (c.enc m).size := by omega
  simp only [decodeFrame, readHeader_at (Nat.lt_of_le_of_lt hcap hcap32) h1,
    Nat.not_lt.mpr hcap, ↓reduceIte, hn, h2.extract, decodeBody_rt c m hv]
  simp only [ByteArray.size_append, size_header, Nat.add_assoc]

/-- **Framed round trip**. -/
theorem decodeFrame_encodeFrame {α : Type} (c : Codec α) {cap : Nat} {m : α}
    (hv : c.valid m = true) (hcap : (c.enc m).size ≤ cap) (hcap32 : cap < 2 ^ 32) :
    decodeFrame c cap (encodeFrame c m) 0 = .ok m (encodeFrame c m).size := by
  have h : At (encodeFrame c m) 0 (encodeFrame c m) := ⟨Nat.zero_le _, [], by simp⟩
  rw [decodeFrame_at c hv hcap hcap32 h, Nat.zero_add]

/-- **Bounded**: a header above the cap is an error (the payload is neither awaited nor read). -/
theorem decodeFrame_tooLong {α : Type} (c : Codec α) {cap len : Nat} {bs : ByteArray} {p : Nat}
    (h : readHeader bs p = some len) (hl : cap < len) :
    decodeFrame c cap bs p = .error (.tooLong len cap) := by
  simp [decodeFrame, h, hl]

/-- A decoded frame ends inside the buffer and at most `4 + cap` bytes after its start. -/
theorem decodeFrame_next_le {α : Type} (c : Codec α) {cap : Nat} {bs : ByteArray} {p q : Nat}
    {m : α} (h : decodeFrame c cap bs p = .ok m q) : q ≤ p + 4 + cap ∧ q ≤ bs.size := by
  unfold decodeFrame at h
  split at h
  · cases h
  · rename_i len _
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; omega
        · cases h

/-- Concatenated frames (specification). -/
def framesSpec {α : Type} (c : Codec α) : List α → ByteArray
  | [] => .empty
  | m :: ms => encodeFrame c m ++ framesSpec c ms

/-- Concatenated frames. -/
def encodeFrames {α : Type} (c : Codec α) (ms : List α) : ByteArray :=
  ms.foldl (fun acc m => acc ++ encodeFrame c m) .empty

/-- The fast concatenation is the specification. -/
theorem encodeFrames_eq {α : Type} (c : Codec α) (ms : List α) :
    encodeFrames c ms = framesSpec c ms := by
  suffices ∀ init, ms.foldl (fun acc m => acc ++ encodeFrame c m) init = init ++ framesSpec c ms by
    simpa [encodeFrames] using this .empty
  induction ms with
  | nil => simp [framesSpec]
  | cons m ms ih => intro init; rw [List.foldl_cons, ih, framesSpec, ByteArray.append_assoc]

/-- Decode frames from `p` to the end of `bs` (accumulating in reverse). -/
def decodeStreamAux {α : Type} (c : Codec α) (cap : Nat) (bs : ByteArray) :
    Nat → Nat → List α → Except DecodeError (List α)
  | 0, p, _ => .error (.badValue p)
  | fuel + 1, p, acc =>
    if p = bs.size then .ok acc.reverse
    else match decodeFrame c cap bs p with
      | .ok m q => if q ≤ p then .error (.badValue p) else decodeStreamAux c cap bs fuel q (m :: acc)
      | .incomplete => .error (.truncated p)
      | .error e => .error e

/-- Decode a buffer that must hold whole frames only. -/
def decodeStream {α : Type} (c : Codec α) (cap : Nat) (bs : ByteArray) : Except DecodeError (List α) :=
  decodeStreamAux c cap bs (bs.size + 1) 0 []

/-- A frame is the payload plus 4 header bytes. -/
theorem size_encodeFrame {α : Type} (c : Codec α) (m : α) :
    (encodeFrame c m).size = 4 + (c.enc m).size := by
  simp [encodeFrame, ByteArray.size_append, size_header]

/-- No more frames than bytes. -/
theorem length_le_framesSpec {α : Type} (c : Codec α) : ∀ ms : List α, ms.length ≤ (framesSpec c ms).size
  | [] => by simp
  | m :: ms => by
    have := length_le_framesSpec c ms
    simp only [List.length_cons, framesSpec, ByteArray.size_append, size_encodeFrame]
    omega

/-- Stream round trip from any position. -/
theorem decodeStreamAux_rt {α : Type} (c : Codec α) {cap : Nat} (hcap32 : cap < 2 ^ 32)
    (bs : ByteArray) : ∀ (ms : List α) (fuel p : Nat) (acc : List α),
    (∀ m ∈ ms, c.valid m = true ∧ (c.enc m).size ≤ cap) → At bs p (framesSpec c ms) →
    p + (framesSpec c ms).size = bs.size → ms.length < fuel →
    decodeStreamAux c cap bs fuel p acc = .ok (acc.reverse ++ ms)
  | [], fuel + 1, p, acc, _, _, he, _ => by
    simp only [framesSpec] at he
    simp [decodeStreamAux, show p = bs.size by simpa using he]
  | m :: ms, fuel + 1, p, acc, hv, h, he, hf => by
    simp only [framesSpec] at h he
    obtain ⟨h1, h2⟩ := h.append
    have hm := hv m (List.mem_cons_self ..)
    have hsz := size_encodeFrame c m
    rw [ByteArray.size_append] at he
    have hne : ¬ p = bs.size := by omega
    have hq : ¬ p + (encodeFrame c m).size ≤ p := by omega
    simp only [decodeStreamAux, hne, ↓reduceIte, decodeFrame_at c hm.1 hm.2 hcap32 h1, hq]
    rw [decodeStreamAux_rt c hcap32 bs ms fuel _ (m :: acc)
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h2 (by omega) (by simp at hf; omega)]
    simp
  | _ :: _, 0, _, _, _, _, _, hf => by simp at hf

/-- **Framing**: a stream of encoded frames decodes back to the list of messages. -/
theorem decodeStream_encodeFrames {α : Type} (c : Codec α) {cap : Nat} (hcap32 : cap < 2 ^ 32)
    (ms : List α) (hv : ∀ m ∈ ms, c.valid m = true ∧ (c.enc m).size ≤ cap) :
    decodeStream c cap (encodeFrames c ms) = .ok ms := by
  rw [encodeFrames_eq]
  have h : At (framesSpec c ms) 0 (framesSpec c ms) := ⟨Nat.zero_le _, [], by simp⟩
  have := length_le_framesSpec c ms
  unfold decodeStream
  simpa using decodeStreamAux_rt c hcap32 _ ms _ 0 [] hv h (by simp) (by omega)

/-- The header depends only on its own 4 bytes. -/
theorem readHeader_extract {bs : ByteArray} {k : Nat} (hk : 4 ≤ k) (hks : k ≤ bs.size) :
    readHeader (bs.extract 0 k) 0 = readHeader bs 0 := by
  have hs : (bs.extract 0 k).size = k := by simp [ByteArray.size_extract]; omega
  simp only [readHeader, hs, Nat.zero_add, show 4 ≤ k from hk, show 4 ≤ bs.size by omega,
    ↓reduceDIte, ByteArray.getElem_extract]

/-- **No early message**: every strict prefix of a frame (within the cap) is `incomplete`, never a decoded message. -/
theorem decodeFrame_prefix {α : Type} (c : Codec α) {cap : Nat} {m : α} {k : Nat}
    (hcap : (c.enc m).size ≤ cap) (hcap32 : cap < 2 ^ 32) (hk : k < (encodeFrame c m).size) :
    decodeFrame c cap ((encodeFrame c m).extract 0 k) 0 = .incomplete := by
  have hs : ((encodeFrame c m).extract 0 k).size = k := by
    simp [ByteArray.size_extract]; omega
  have hsz := size_encodeFrame c m
  by_cases h4 : 4 ≤ k
  · have hh : At (encodeFrame c m) 0 (header (c.enc m).size) :=
      (show At (encodeFrame c m) 0 (encodeFrame c m) from ⟨Nat.zero_le _, [], by simp⟩).append.1
    have hr := readHeader_at (Nat.lt_of_le_of_lt hcap hcap32) hh
    simp only [decodeFrame, readHeader_extract h4 (Nat.le_of_lt hk), hr, Nat.not_lt.mpr hcap,
      ↓reduceIte, hs]
    split
    · rfl
    · omega
  · simp [decodeFrame, readHeader, hs, show ¬ 4 ≤ k from h4]


/-! ## Size caps (from `Limits`) -/

/-- The largest payload a 4-byte header can describe. -/
def frameMax : Nat := 2 ^ 32 - 1

/-- **Request cap**: the largest request payload the worker accepts — the document bytes of
an `openDoc` (`Limits.maxInputBytes`) plus 64 bytes of framing fields, at most `frameMax`. -/
def requestCap (l : Limits) : Nat := min (l.maxInputBytes + 64) frameMax

/-- **Response cap**: the largest response payload the client accepts — an RGBA page image
of `Limits.maxPageSide` pixels square plus 1 MiB, at most `frameMax`. -/
def responseCap (l : Limits) : Nat := min (4 * l.maxPageSide * l.maxPageSide + (1 <<< 20)) frameMax

/-- Both caps fit the 4-byte header. -/
theorem requestCap_lt (l : Limits) : requestCap l < 2 ^ 32 := by
  unfold requestCap frameMax; omega

/-- Both caps fit the 4-byte header. -/
theorem responseCap_lt (l : Limits) : responseCap l < 2 ^ 32 := by
  unfold responseCap frameMax; omega

/-! ## Message payload types -/

open Codec

/-- `Raster.Geom.Pt` as two rationals. -/
def pt : Codec Raster.Geom.Pt :=
  iso (pair rat rat) (fun p => (p.x, p.y)) (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)

/-- `Raster.Geom.Box` as four rationals. -/
def box : Codec Raster.Geom.Box :=
  iso (pair rat (pair rat (pair rat rat))) (fun b => (b.llx, b.lly, b.urx, b.ury))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun _ => rfl)

/-- The largest `Decimal` scale (digits after the point) the protocol carries (task 13.59, fuzz
finding of the `worker` target): the shells compute `10 ^ scale` on decoded decimals
(`Doc.numLe` in the `rect` decoder, `Decimal.toRat`), and the runtime aborts the process on a
power whose exponent is above `2^24` ("Nat.pow exponent is too big"), so a worker answer with a
scale near `2^140` stopped the GUI. 65,536 digits is far beyond any number a PDF writer emits;
a document whose facts would carry more is answered with the `responseTooLarge` error (an
invalid answer is never sent, `frameResponse`). -/
def maxDecimalScale : Nat := 65536

/-- `Decimal` as its mantissa and scale; a scale above `maxDecimalScale` is `badValue`. -/
def decimal : Codec Decimal :=
  guarded (iso (pair int nat) (fun d => (d.mantissa, d.scale)) (fun x => ⟨x.1, x.2⟩) (fun _ => rfl))
    (fun d => decide (d.scale ≤ maxDecimalScale))

/-- An optional `Decimal` (a fit argument). -/
abbrev ODec := Option Decimal

/-- The payload of each `Fit` tag. -/
def FitP : Nat → Type
  | 0 => ODec × ODec × ODec
  | 1 => Unit
  | 2 => ODec
  | 3 => ODec
  | 4 => ODec × ODec × ODec × ODec
  | 5 => Unit
  | 6 => ODec
  | 7 => ODec
  | 8 => ByteArray
  | _ => Empty

/-- The payload codec of each `Fit` tag. -/
def fitCs : (t : Nat) → Codec (FitP t)
  | 0 => pair (option decimal) (pair (option decimal) (option decimal))
  | 1 => unit
  | 2 => option decimal
  | 3 => option decimal
  | 4 => pair (option decimal) (pair (option decimal) (pair (option decimal) (option decimal)))
  | 5 => unit
  | 6 => option decimal
  | 7 => option decimal
  | 8 => bytes
  | t + 9 => reject (t + 9)

/-- A fit specification (`Core.Doc.Nav.Fit`) as a tagged payload. -/
def Fit.toSig : Doc.Nav.Fit → (t : Nat) × FitP t
  | .xyz l t z => ⟨0, (l, t, z)⟩
  | .fit => ⟨1, ()⟩
  | .fitH t => ⟨2, t⟩
  | .fitV l => ⟨3, l⟩
  | .fitR l b r t => ⟨4, (l, b, r, t)⟩
  | .fitB => ⟨5, ()⟩
  | .fitBH t => ⟨6, t⟩
  | .fitBV l => ⟨7, l⟩
  | .unknown n => ⟨8, ⟨n.toArray⟩⟩

/-- The inverse of `Fit.toSig`. -/
def Fit.ofSig : (t : Nat) × FitP t → Doc.Nav.Fit
  | ⟨0, (l, t, z)⟩ => .xyz l t z
  | ⟨1, _⟩ => .fit
  | ⟨2, t⟩ => .fitH t
  | ⟨3, l⟩ => .fitV l
  | ⟨4, (l, b, r, t)⟩ => .fitR l b r t
  | ⟨5, _⟩ => .fitB
  | ⟨6, t⟩ => .fitBH t
  | ⟨7, l⟩ => .fitBV l
  | ⟨8, n⟩ => .unknown n.data.toList
  | ⟨_ + 9, e⟩ => e.elim

/-- `Core.Doc.Nav.Fit`. -/
def fit : Codec Doc.Nav.Fit :=
  iso (sigma fitCs) Fit.toSig Fit.ofSig (fun f => by cases f <;> rfl)

/-- Where an outline item or a link leads (`SafePdf.Api.Target`). -/
inductive Target where
  /-- Nothing. -/
  | none
  /-- A page of the document (0-based) with its fit specification. -/
  | page (index : Nat) (fitSpec : Doc.Nav.Fit)
  /-- An explicit destination whose page is not in the document. -/
  | danglingDest (fitSpec : Doc.Nav.Fit)
  /-- A named destination that was not found. -/
  | unresolved (name : String)
  /-- A URI action (never followed). -/
  | uri (uri : String)
  /-- Another action, by its `/S` name (never run). -/
  | action (kind : String)
  deriving DecidableEq, Repr, Inhabited

/-- The payload of each `Target` tag. -/
def TargetP : Nat → Type
  | 0 => Unit
  | 1 => Nat × Doc.Nav.Fit
  | 2 => Doc.Nav.Fit
  | 3 => String
  | 4 => String
  | 5 => String
  | _ => Empty

/-- The payload codec of each `Target` tag. -/
def targetCs : (t : Nat) → Codec (TargetP t)
  | 0 => unit
  | 1 => pair nat fit
  | 2 => fit
  | 3 => string
  | 4 => string
  | 5 => string
  | t + 6 => reject (t + 6)

/-- `Target` as a tagged payload. -/
def Target.toSig : Target → (t : Nat) × TargetP t
  | .none => ⟨0, ()⟩
  | .page i f => ⟨1, (i, f)⟩
  | .danglingDest f => ⟨2, f⟩
  | .unresolved n => ⟨3, n⟩
  | .uri u => ⟨4, u⟩
  | .action k => ⟨5, k⟩

/-- The inverse of `Target.toSig`. -/
def Target.ofSig : (t : Nat) × TargetP t → Target
  | ⟨0, _⟩ => .none
  | ⟨1, (i, f)⟩ => .page i f
  | ⟨2, f⟩ => .danglingDest f
  | ⟨3, n⟩ => .unresolved n
  | ⟨4, u⟩ => .uri u
  | ⟨5, k⟩ => .action k
  | ⟨_ + 6, e⟩ => e.elim

/-- `Target`. -/
def target : Codec Target :=
  iso (sigma targetCs) Target.toSig Target.ofSig (fun x => by cases x <;> rfl)

/-- One extracted glyph (`SafePdf.Api.Glyph`). -/
structure Glyph where
  /-- Unicode text. -/
  text : String
  /-- Origin on the baseline, page space. -/
  origin : Raster.Geom.Pt
  /-- Page-space box. -/
  box : Raster.Geom.Box
  /-- Page-space font size. -/
  fontSize : Rat
  /-- Baseline direction in quarter turns. -/
  dir : Nat
  /-- Whether the glyph paints. -/
  visible : Bool
  /-- Provenance: display-list item. -/
  item : Nat
  /-- Provenance: index within the run. -/
  seq : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `Glyph`. -/
def glyph : Codec Glyph :=
  iso (pair string (pair pt (pair box (pair rat (pair nat (pair bool (pair nat nat)))))))
    (fun g => (g.text, g.origin, g.box, g.fontSize, g.dir, g.visible, g.item, g.seq))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)

/-- One outline item (`SafePdf.Api.OutlineItem`). -/
structure OutlineItem where
  /-- Title, decoded. -/
  title : String
  /-- Nesting depth. -/
  depth : Nat
  /-- Where it leads. -/
  target : Target
  /-- `/Count`. -/
  count : Option Int
  deriving DecidableEq, Repr, Inhabited

/-- `OutlineItem`. -/
def outlineItem : Codec OutlineItem :=
  iso (pair string (pair nat (pair target (option int))))
    (fun o => (o.title, o.depth, o.target, o.count)) (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩)
    (fun _ => rfl)

/-- A link of a page (`SafePdf.Api.Link`). -/
structure Link where
  /-- `/Rect`, page space. -/
  rect : Raster.Geom.Box
  /-- Where it leads. -/
  target : Target
  deriving DecidableEq, Repr, Inhabited

/-- `Link`. -/
def link : Codec Link :=
  iso (pair box target) (fun l => (l.rect, l.target)) (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)

theorem bytes_ne (b : ByteArray) : 0 < (bytes.enc b).size := by
  have := nat_ne b.size
  simp only [bytes, ByteArray.size_append]; simp only [nat] at this; omega

theorem string_ne (s : String) : 0 < (string.enc s).size := bytes_ne _

theorem rat_ne (q : Rat) : 0 < (rat.enc q).size :=
  partialIso_ne _ _ _ _ (pair_ne_left _ _ (iso_ne _ _ _ _ nat_ne)) q

theorem glyph_ne (g : Glyph) : 0 < (glyph.enc g).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ string_ne) g

theorem outlineItem_ne (o : OutlineItem) : 0 < (outlineItem.enc o).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ string_ne) o

theorem link_ne (l : Link) : 0 < (link.enc l).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ (iso_ne _ _ _ _ (pair_ne_left _ _ rat_ne))) l

/-! ## Task 12.2d: selection index, viewer links, layers state, limits -/

/-- One cell of a page's selection and search index (`App.Select.Cell`, task 12.2d): a glyph's
text in reading order, the separator the layout puts before it, its page-space box and the
index of its line. -/
structure Cell where
  /-- The glyph's text (`""` for an overprinted duplicate). -/
  text : String
  /-- The separator before it (`""`, a space or a line break). -/
  sep : String
  /-- Page-space box (`Select.glyphBox`). -/
  box : Raster.Geom.Box
  /-- Index of its line. -/
  line : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `Cell`. -/
def cell : Codec Cell :=
  iso (pair string (pair string (pair box nat))) (fun c => (c.text, c.sep, c.box, c.line))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun _ => rfl)

/-- Cells encode non-empty. -/
theorem cell_ne (c : Cell) : 0 < (cell.enc c).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ string_ne) c

/-- Booleans encode non-empty. -/
theorem bool_ne (b : Bool) : 0 < (bool.enc b).size := partialIso_ne _ _ _ _ u8_ne b

/-- What activating a link does, as the viewer sees it (`App.Links.Action`, task 12.2d). -/
inductive Action where
  /-- Jump to page `page` (0-based), optionally to a page-space left edge and top edge. -/
  | goto (page : Nat) (left top : Option Rat)
  /-- A `/URI` action with its address as shown (percent-encoded). -/
  | uri (s : String)
  /-- A destination whose page is not in the document. -/
  | badPage
  /-- A named destination that was not found. -/
  | unresolved (name : String)
  /-- Another action type (never followed). -/
  | other (kind : String)
  /-- No destination or action. -/
  | none
  deriving DecidableEq, Repr, Inhabited

/-- The payload of each `Action` tag. -/
def ActionP : Nat → Type
  | 0 => Nat × Option Rat × Option Rat
  | 1 => String
  | 2 => Unit
  | 3 => String
  | 4 => String
  | 5 => Unit
  | _ => Empty

/-- The payload codec of each `Action` tag. -/
def actionCs : (t : Nat) → Codec (ActionP t)
  | 0 => pair nat (pair (option rat) (option rat))
  | 1 => string
  | 2 => unit
  | 3 => string
  | 4 => string
  | 5 => unit
  | t + 6 => reject (t + 6)

/-- `Action` as a tagged payload. -/
def Action.toSig : Action → (t : Nat) × ActionP t
  | .goto p l t => ⟨0, (p, l, t)⟩
  | .uri s => ⟨1, s⟩
  | .badPage => ⟨2, ()⟩
  | .unresolved n => ⟨3, n⟩
  | .other k => ⟨4, k⟩
  | .none => ⟨5, ()⟩

/-- The inverse of `Action.toSig`. -/
def Action.ofSig : (t : Nat) × ActionP t → Action
  | ⟨0, (p, l, t)⟩ => .goto p l t
  | ⟨1, s⟩ => .uri s
  | ⟨2, _⟩ => .badPage
  | ⟨3, n⟩ => .unresolved n
  | ⟨4, k⟩ => .other k
  | ⟨5, _⟩ => .none
  | ⟨_ + 6, e⟩ => e.elim

/-- `Action`. -/
def action : Codec Action :=
  iso (sigma actionCs) Action.toSig Action.ofSig (fun x => by cases x <;> rfl)

/-- A link of a page as the viewer reads it (`App.Links.Link`, task 12.2d). -/
structure ViewLink where
  /-- `/Rect`, normalized, page space. -/
  box : Raster.Geom.Box
  /-- What clicking it does. -/
  action : Action
  deriving DecidableEq, Repr, Inhabited

/-- `ViewLink`. -/
def viewLink : Codec ViewLink :=
  iso (pair box action) (fun l => (l.box, l.action)) (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)

/-- Viewer links encode non-empty. -/
theorem viewLink_ne (l : ViewLink) : 0 < (viewLink.enc l).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ (iso_ne _ _ _ _ (pair_ne_left _ _ rat_ne))) l

/-- An optional content group key (object number, generation). -/
def ocKey : Codec (Nat × Nat) := pair nat nat

/-- Keys encode non-empty. -/
theorem ocKey_ne (k : Nat × Nat) : 0 < (ocKey.enc k).size := pair_ne_left _ _ nat_ne k

/-- **A layers state** (`Core.Doc.OptionalContent.State`, task 12.2d): the known groups and the
groups that are OFF. -/
def ocState : Codec Doc.OptionalContent.State :=
  iso (pair (list ocKey ocKey_ne) (list ocKey ocKey_ne)) (fun s => (s.known, s.off))
    (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)

/-- The fields of `Limits`, in declaration order. -/
def Limits.toList (l : Limits) : List Nat :=
  [l.maxInputBytes, l.maxDecodedStreamBytes, l.maxDecodedTotalBytes, l.maxImagePixels,
   l.maxObjectDepth, l.maxObjects, l.maxXObjectDepth, l.maxGStateDepth, l.maxOpsPerPage,
   l.maxRevisions, l.maxRepairFailures, l.maxFilters, l.maxFontGlyphs, l.maxFontSubrs,
   l.glyphFuel, l.maxFormsPerPage, l.maxCFFGlyphs, l.fontFuel, l.maxFontDicts, l.curveSegCap,
   l.coordLimit, l.maxDashSteps, l.arcSegCap, l.maxPageSide, l.clipCacheSize, l.maxMarkedDepth,
   l.maxFormCacheEntries, l.maxFormCacheBytes, l.maxOCGroups, l.maxOCDepth, l.renderStepFactor,
   l.renderStepFloor, l.maxCachedObjStmBytes, l.maxDerDepth, l.maxDerBytes,
   l.maxCertChain, l.maxSigNodes, l.maxSigFieldDepth, l.maxCertBag, l.maxSigAnchors,
   l.maxSigAnchorBytes]

/-- `Limits` from its fields (`none` unless there are exactly 41; task 14.9 appended
`maxSigAnchors` and `maxSigAnchorBytes`). -/
def Limits.ofList? : List Nat → Option Limits
  | a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 ::
    a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 ::
    a28 :: a29 :: a30 :: a31 :: a32 :: a33 :: a34 :: a35 :: a36 :: a37 :: a38 :: a39 :: a40 ::
    a41 :: [] =>
    some ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41⟩
  | _ => none

/-- **`Limits`** (task 12.2d: the viewer's limits, passed to the worker at startup). -/
def limitsC : Codec Limits :=
  partialIso (list nat nat_ne) Limits.toList Limits.ofList? (fun _ => rfl)

/-! ### Startup arguments (task 12.2d)

The worker reads no environment, and it reads its fonts **before** it confines itself, so its
configuration arrives as command-line flags, parsed before `Sandbox.prepare`:
`--limits=HEX` (the `limitsC` encoding in lower-case hexadecimal), `--no-subst` (no
substitute fonts), `--home=DIR` (search `DIR/Library/Fonts`, as the viewer does for `$HOME`),
`--font-dir=DIR` (repeatable; the viewer's `$SAFEPDF_FONT_DIR` entries, in order) and the
test hook `--test-stall-ms=N`. Task 12.3 adds the worker's resource ceilings
`--mem-limit-mib=N` and `--cpu-limit-s=N` (applied before confinement, `Sandbox.fence`) and
the test hook `--test-spin-ms=N`. -/

/-- A hexadecimal digit (lower case) of `n < 16`. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- The value of a lower-case hexadecimal digit. -/
def hexVal? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87) else none

/-- Bytes as hexadecimal digits, two per byte. -/
def hexEnc : List UInt8 → List Char
  | [] => []
  | b :: bs => hexDigit (b.toNat / 16) :: hexDigit (b.toNat % 16) :: hexEnc bs

/-- Hexadecimal digits as bytes (`none`: odd length or a non-digit). -/
def hexDec : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | h :: l :: rest =>
    match hexVal? h, hexVal? l, hexDec rest with
    | some a, some b, some r => some ((a * 16 + b).toUInt8 :: r)
    | _, _, _ => none

/-- Every digit reads back. -/
theorem hexVal_hexDigit : ∀ n : Fin 16, hexVal? (hexDigit n.val) = some n.val := by decide

/-- **Hexadecimal round trip**. -/
theorem hexDec_hexEnc : ∀ bs : List UInt8, hexDec (hexEnc bs) = some bs
  | [] => rfl
  | b :: bs => by
    have h1 := hexVal_hexDigit ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩
    have h2 := hexVal_hexDigit ⟨b.toNat % 16, by omega⟩
    simp only at h1 h2
    simp only [hexEnc, hexDec, h1, h2, hexDec_hexEnc bs]
    have : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
    rw [this]
    simp

/-- The `--limits=` value of `l`. -/
def limitsHex (l : Limits) : String := String.ofList (hexEnc (limitsC.enc l).data.toList)

/-- The limits of a `--limits=` value. -/
def limitsOfHex? (s : String) : Option Limits :=
  (hexDec s.toList).bind fun bs => (decodeBody limitsC ⟨bs.toArray⟩).toOption

/-- **Limits round trip** (startup argument): the worker reads back exactly the limits the
client passed (numbers below `2^140`). -/
theorem limitsOfHex_limitsHex (l : Limits) (hv : limitsC.valid l = true) :
    limitsOfHex? (limitsHex l) = some l := by
  simp only [limitsOfHex?, limitsHex, String.toList_ofList, hexDec_hexEnc, Option.bind_some,
    Array.toArray_toList]
  rw [decodeBody_rt limitsC l hv]
  rfl

/-- The worker's startup configuration (task 12.2d). -/
structure StartConfig where
  /-- Limits for parsing, rendering and the frame caps. -/
  limits : Limits := {}
  /-- No substitute fonts (the viewer's `SAFEPDF_SUBST_FONTS=0`). -/
  noSubst : Bool := false
  /-- The home directory whose `Library/Fonts` is searched (the viewer's `$HOME`). -/
  home : Option String := none
  /-- Extra font directories (the viewer's `$SAFEPDF_FONT_DIR`), in order. -/
  fontDirs : List String := []
  /-- Test hook: sleep before each render (ms, capped by the worker). -/
  stallMs : Nat := 0
  /-- Task 12.3: the worker's memory ceiling in MiB (`0`: none), enforced by the operating
  system or a watchdog outside Lean's cost model (`Sandbox.fence`). -/
  memLimitMiB : Nat := 0
  /-- Task 12.3: the CPU time one request may use, in seconds (`0`: none), enforced with
  `RLIMIT_CPU`, re-armed before every request (`Sandbox.fence`). -/
  cpuLimitS : Nat := 0
  /-- Task 12.3, test hook: busy-loop this many ms before each render (capped by the worker),
  to exercise the CPU fence. -/
  spinMs : Nat := 0
  deriving Inhabited

/-- The command-line flags of a configuration. -/
def StartConfig.toArgs (c : StartConfig) : Array String :=
  #[s!"--limits={limitsHex c.limits}"] ++ (if c.noSubst then #["--no-subst"] else #[]) ++
    (c.home.map (fun h => #[s!"--home={h}"])).getD #[] ++
    (c.fontDirs.map (s!"--font-dir={·}")).toArray ++
    (if c.stallMs > 0 then #[s!"--test-stall-ms={c.stallMs}"] else #[]) ++
    (if c.memLimitMiB > 0 then #[s!"--mem-limit-mib={c.memLimitMiB}"] else #[]) ++
    (if c.cpuLimitS > 0 then #[s!"--cpu-limit-s={c.cpuLimitS}"] else #[]) ++
    (if c.spinMs > 0 then #[s!"--test-spin-ms={c.spinMs}"] else #[])

/-- One flag applied to a configuration (`.error`: an argument the worker does not
understand). -/
def StartConfig.applyArg (c : StartConfig) (a : String) : Except String StartConfig :=
  if a == "--no-subst" then .ok { c with noSubst := true }
  else if let some v := a.dropPrefix? "--limits=" then
    match limitsOfHex? v.toString with
    | some l => .ok { c with limits := l }
    | none => .error "bad --limits value"
  else if let some v := a.dropPrefix? "--home=" then .ok { c with home := some v.toString }
  else if let some v := a.dropPrefix? "--font-dir=" then
    .ok { c with fontDirs := c.fontDirs ++ [v.toString] }
  else if let some v := a.dropPrefix? "--test-stall-ms=" then
    match v.toString.toNat? with
    | some n => .ok { c with stallMs := n }
    | none => .error "bad --test-stall-ms value"
  else if let some v := a.dropPrefix? "--mem-limit-mib=" then
    match v.toString.toNat? with
    | some n => .ok { c with memLimitMiB := n }
    | none => .error "bad --mem-limit-mib value"
  else if let some v := a.dropPrefix? "--cpu-limit-s=" then
    match v.toString.toNat? with
    | some n => .ok { c with cpuLimitS := n }
    | none => .error "bad --cpu-limit-s value"
  else if let some v := a.dropPrefix? "--test-spin-ms=" then
    match v.toString.toNat? with
    | some n => .ok { c with spinMs := n }
    | none => .error "bad --test-spin-ms value"
  else .error s!"unknown argument: {a}"

/-- Parse the worker's flags (`.error`: the first argument it does not understand). -/
def StartConfig.ofArgs (args : List String) : Except String StartConfig :=
  args.foldlM StartConfig.applyArg {}

#guard match StartConfig.ofArgs ["--mem-limit-mib=2048", "--cpu-limit-s=60", "--test-spin-ms=5"] with
  | .ok c => c.memLimitMiB == 2048 && c.cpuLimitS == 60 && c.spinMs == 5
  | .error _ => false
#guard match StartConfig.ofArgs ({ memLimitMiB := 7, cpuLimitS := 3 } : StartConfig).toArgs.toList with
  | .ok c => c.memLimitMiB == 7 && c.cpuLimitS == 3 && c.spinMs == 0
  | .error _ => false
#guard (StartConfig.ofArgs ["--mem-limit-mib=x"]).toOption.isNone

/-! ## Task 13.13a: document facts and attachments

The facts the shells read from the open document at open (`docFacts`): per page the effective
CropBox as the layout uses it (`Box.ofRect page.cropBox`), the effective `/Rotate` and the page
label (`App.Links.labels`); the open settings (`Core.Doc.OpenSettings.read`); the layers
configuration (`Core.Doc.OptionalContent.read`); the attachments list
(`Core.Doc.Attachments.list`); the protection state Save checks (`App.Save.protection`); and
the saved-marks scan (`App.Save.scan`, the input of `Save.edits`, with `Save.readMarks`).

Where a core type has decidable equality its values travel as they are. Three core types need
a wire form: `Settings n` and `Dest n` carry a `Fin n` page (`OpenFacts`, `DestFacts`: the page
as a number; `OpenFacts.toSettings` restores the core value, `toSettings_ofSettings`), the
layers `/Order` is a nested inductive (`OrderItem`: a preorder list with the number of children
of each node, behind a root header; `unflatten_flatten`), and `Group` has no decidable equality
(`GroupFacts`); `LayersFacts.toConfig_ofConfig` restores the configuration. `Attachments.Listing`
(with `Doc.Rect`) and `Marks.Mark` travel as they are; their decidable equality is derived here
(the core and shell types declare none). -/

/-! ### Shared codecs -/

/-- Raw bytes kept as a list (PDF strings in the core). -/
def rawBytes : Codec (List UInt8) :=
  iso bytes (fun l => ⟨l.toArray⟩) (fun b => b.data.toList) (fun _ => by simp)

/-- Lists encode non-empty (their count). -/
theorem list_ne {α : Type} (c : Codec α) (h : ∀ x, 0 < (c.enc x).size) (xs : List α) :
    0 < ((list c h).enc xs).size := by
  have := nat_ne xs.length
  simp only [nat] at this
  simp only [list]
  rw [foldl_encItems, ByteArray.size_append]
  omega

/-- Options encode non-empty (their tag). -/
theorem option_ne {α : Type} (c : Codec α) (x : Option α) : 0 < ((option c).enc x).size :=
  iso_ne _ _ _ _ (sigma_ne _) x

/-- Points encode non-empty. -/
theorem pt_ne (p : Raster.Geom.Pt) : 0 < (pt.enc p).size := iso_ne _ _ _ _ (pair_ne_left _ _ rat_ne) p

/-- Boxes encode non-empty. -/
theorem box_ne (b : Raster.Geom.Box) : 0 < (box.enc b).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ rat_ne) b

/-- A pair of numbers (an object reference). -/
def natPair : Codec (Nat × Nat) := pair nat nat

/-- An enumeration as its index: `toNat` and a partial inverse `ofNat?`. -/
def enum {α : Type} (toNat : α → Nat) (ofNat? : Nat → Option α)
    (h : ∀ a, ofNat? (toNat a) = some a) : Codec α :=
  partialIso nat toNat ofNat? h

/-- Enumerations encode non-empty. -/
theorem enum_ne {α : Type} (toNat : α → Nat) (ofNat? : Nat → Option α) (h) (x : α) :
    0 < ((enum toNat ofNat? h).enc x).size := partialIso_ne _ _ _ _ nat_ne x

/-! ### Pages -/

/-- **One page's facts** (task 13.13a): the effective CropBox as the shells lay it out
(`Raster.Geom.Box.ofRect page.cropBox`, origin included: what `Api.pageInfo`, the renderer, the
Tk layout `Viewer.viewParamsAt` and the macOS `Ffi.V2.pageGeom` use), the effective `/Rotate` in
quarter turns, the page label (`App.Links.labels`) and, since task 13.59, the number of elements
of the page's `/Annots` list as the writer counts it (rule A16, `Serve.annotsCount`). -/
structure PageFacts where
  /-- The effective CropBox, page space. -/
  crop : Raster.Geom.Box
  /-- `/Rotate` in quarter turns (0–3). -/
  rotation : Nat
  /-- The page label as text (`App.Links.labels`). -/
  label : String
  /-- Task 13.59: the elements of the page's `/Annots` list, all of them (not only the first
  `Annot.maxAnnots` the readers look at), as the writer's cap check counts the original list
  (`Core.Write.Annots.editCount` of an edit that adds and removes nothing; 0 when the page or its
  list cannot be read, where the writer refuses on its own). -/
  annots : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `PageFacts` (task 13.59: the `/Annots` count is a fourth number after the label). -/
def pageFacts : Codec PageFacts :=
  iso (pair box (pair nat (pair string nat))) (fun p => (p.crop, p.rotation, p.label, p.annots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun _ => rfl)

/-- Page facts encode non-empty. -/
theorem pageFacts_ne (p : PageFacts) : 0 < (pageFacts.enc p).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ box_ne) p

/-- **Round trip of one page's facts** (task 13.59): page facts with numbers in range decode
back, `/Annots` count included, from any occurrence of their encoding. -/
theorem pageFacts_rt (p : PageFacts) (bs : ByteArray) (q : Nat) (hv : pageFacts.valid p = true)
    (h : At bs q (pageFacts.enc p)) :
    pageFacts.dec bs q = .ok (p, q + (pageFacts.enc p).size) :=
  pageFacts.rt p bs q hv h

/-- The encoding of one page's facts is its four fields one after the other (task 13.59: the
`/Annots` count adds exactly its own LEB128 number). -/
theorem pageFacts_size (p : PageFacts) :
    (pageFacts.enc p).size = (box.enc p.crop).size + (nat.enc p.rotation).size +
      (string.enc p.label).size + (nat.enc p.annots).size := by
  have h : pageFacts.enc p =
      box.enc p.crop ++ (nat.enc p.rotation ++ (string.enc p.label ++ nat.enc p.annots)) := rfl
  rw [h]
  simp only [ByteArray.size_append]
  omega

/-- Page facts are valid exactly when their box, rotation, label and `/Annots` count are (task
13.59: the count is one more number below `2^140`). -/
theorem pageFacts_valid (p : PageFacts) :
    pageFacts.valid p = (box.valid p.crop && nat.valid p.rotation && string.valid p.label &&
      nat.valid p.annots) := by
  have h : pageFacts.valid p =
      (box.valid p.crop && (nat.valid p.rotation && (string.valid p.label &&
        nat.valid p.annots))) := rfl
  rw [h]
  simp only [Bool.and_assoc]

/-! ### Open settings -/

section OpenSettingsCodecs
open Doc.OpenSettings (PageLayout PageMode Direction Prefs Issue Settings)

/-- The index of a page layout. -/
def layoutToNat : PageLayout → Nat
  | .singlePage => 0 | .oneColumn => 1 | .twoColumnLeft => 2 | .twoColumnRight => 3
  | .twoPageLeft => 4 | .twoPageRight => 5

/-- The page layout of an index. -/
def layoutOfNat? : Nat → Option PageLayout
  | 0 => some .singlePage | 1 => some .oneColumn | 2 => some .twoColumnLeft
  | 3 => some .twoColumnRight | 4 => some .twoPageLeft | 5 => some .twoPageRight | _ => none

/-- `/PageLayout`. -/
def pageLayout : Codec PageLayout := enum layoutToNat layoutOfNat? (fun k => by cases k <;> rfl)

/-- The index of a page mode. -/
def modeToNat : PageMode → Nat
  | .useNone => 0 | .useOutlines => 1 | .useThumbs => 2 | .fullScreen => 3 | .useOC => 4
  | .useAttachments => 5

/-- The page mode of an index. -/
def modeOfNat? : Nat → Option PageMode
  | 0 => some .useNone | 1 => some .useOutlines | 2 => some .useThumbs | 3 => some .fullScreen
  | 4 => some .useOC | 5 => some .useAttachments | _ => none

/-- `/PageMode`. -/
def pageMode : Codec PageMode := enum modeToNat modeOfNat? (fun k => by cases k <;> rfl)

/-- `/Direction` (0: left to right, 1: right to left). -/
def direction : Codec Direction :=
  enum (fun | .l2r => 0 | .r2l => 1) (fun | 0 => some .l2r | 1 => some .r2l | _ => none)
    (fun k => by cases k <;> rfl)

/-- `/ViewerPreferences`. -/
def prefs : Codec Prefs :=
  iso (pair bool (pair bool (pair bool (pair bool (pair bool (pair bool (pair pageMode direction)))))))
    (fun p => (p.hideToolbar, p.hideMenubar, p.hideWindowUI, p.fitWindow, p.centerWindow,
      p.displayDocTitle, p.nonFullScreen, p.direction))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)

/-- The payload of each `Issue` tag. -/
def IssueP : Nat → Type
  | 0 => String
  | 1 => List UInt8
  | 2 => List UInt8
  | 3 => Unit
  | 4 => Unit
  | _ => Empty

/-- The payload codec of each `Issue` tag. -/
def issueCs : (t : Nat) → Codec (IssueP t)
  | 0 => string
  | 1 => rawBytes
  | 2 => rawBytes
  | 3 => unit
  | 4 => unit
  | t + 5 => reject (t + 5)

/-- `Issue` as a tagged payload. -/
def Issue.toSig : Issue → (t : Nat) × IssueP t
  | .badValue k => ⟨0, k⟩
  | .actionIgnored k => ⟨1, k⟩
  | .destUnresolved n => ⟨2, n⟩
  | .destNotInDocument => ⟨3, ()⟩
  | .titleTooLong => ⟨4, ()⟩

/-- The inverse of `Issue.toSig`. -/
def Issue.ofSig : (t : Nat) × IssueP t → Issue
  | ⟨0, k⟩ => .badValue k
  | ⟨1, k⟩ => .actionIgnored k
  | ⟨2, n⟩ => .destUnresolved n
  | ⟨3, _⟩ => .destNotInDocument
  | ⟨4, _⟩ => .titleTooLong
  | ⟨_ + 5, e⟩ => e.elim

/-- An open-settings issue (what was not honoured). -/
def issue : Codec Issue := iso (sigma issueCs) Issue.toSig Issue.ofSig (fun x => by cases x <;> rfl)

/-- Issues encode non-empty. -/
theorem issue_ne (i : Issue) : 0 < (issue.enc i).size := iso_ne _ _ _ _ (sigma_ne _) i

end OpenSettingsCodecs

/-- The payload of each `PageRef` tag. -/
def PageRefP : Nat → Type
  | 0 => Nat × Nat
  | 1 => Int
  | 2 => Unit
  | _ => Empty

/-- The payload codec of each `PageRef` tag. -/
def pageRefCs : (t : Nat) → Codec (PageRefP t)
  | 0 => natPair
  | 1 => int
  | 2 => unit
  | t + 3 => reject (t + 3)

/-- A destination's page designator as written (`Core.Doc.Nav.PageRef`). -/
def pageRef : Codec Doc.Nav.PageRef :=
  iso (sigma pageRefCs)
    (fun | .ref n g => ⟨0, (n, g)⟩ | .index i => ⟨1, i⟩ | .other => ⟨2, ()⟩)
    (fun | ⟨0, (n, g)⟩ => .ref n g | ⟨1, i⟩ => .index i | ⟨2, _⟩ => .other | ⟨_ + 3, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- **An open destination** on the wire (`Core.Doc.Nav.Dest n` with its page as a number). -/
structure DestFacts where
  /-- The named destination it was reached through. -/
  name : Option (List UInt8)
  /-- The page designator as written. -/
  target : Doc.Nav.PageRef
  /-- The resolved page index. -/
  page : Option Nat
  /-- The fit specification. -/
  fitSpec : Doc.Nav.Fit
  deriving DecidableEq, Repr

/-- `DestFacts`. -/
def destFacts : Codec DestFacts :=
  iso (pair (option rawBytes) (pair pageRef (pair (option nat) fit)))
    (fun d => (d.name, d.target, d.page, d.fitSpec)) (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩)
    (fun _ => rfl)

/-- The wire form of a destination. -/
def DestFacts.ofDest {n : Nat} (d : Doc.Nav.Dest n) : DestFacts :=
  ⟨d.name, d.target, d.page.map (·.val), d.fit⟩

/-- A page number as a page of an `n`-page document. -/
def finOf? (n p : Nat) : Option (Fin n) := if h : p < n then some ⟨p, h⟩ else none

/-- The destination of a wire form in an `n`-page document (a page outside it is `none`). -/
def DestFacts.toDest (n : Nat) (d : DestFacts) : Doc.Nav.Dest n :=
  ⟨d.name, d.target, d.page.bind (finOf? n), d.fitSpec⟩

/-- A destination comes back from its wire form. -/
theorem DestFacts.toDest_ofDest {n : Nat} (d : Doc.Nav.Dest n) : (ofDest d).toDest n = d := by
  obtain ⟨nm, t, p, f⟩ := d
  cases p with
  | none => rfl
  | some i => simp [ofDest, toDest, finOf?, i.isLt]

/-- **The open settings** on the wire (`Core.Doc.OpenSettings.Settings n`, task 13.13a). -/
structure OpenFacts where
  /-- `/PageLayout`, if valid. -/
  layout : Option Doc.OpenSettings.PageLayout := none
  /-- `/PageMode`, if valid. -/
  mode : Option Doc.OpenSettings.PageMode := none
  /-- The open destination. -/
  dest : Option DestFacts := none
  /-- `/ViewerPreferences`. -/
  prefs : Doc.OpenSettings.Prefs := {}
  /-- `/Title` of `/Info`, raw bytes. -/
  title : Option (List UInt8) := none
  /-- What could not be honoured. -/
  issues : List Doc.OpenSettings.Issue := []
  deriving DecidableEq, Repr

/-- `OpenFacts`. -/
def openFacts : Codec OpenFacts :=
  iso (pair (option pageLayout) (pair (option pageMode) (pair (option destFacts) (pair prefs
      (pair (option rawBytes) (list issue issue_ne))))))
    (fun o => (o.layout, o.mode, o.dest, o.prefs, o.title, o.issues))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl)

/-- The wire form of open settings. -/
def OpenFacts.ofSettings {n : Nat} (s : Doc.OpenSettings.Settings n) : OpenFacts :=
  ⟨s.layout, s.mode, s.dest.map DestFacts.ofDest, s.prefs, s.title, s.issues⟩

/-- The open settings of a wire form, for an `n`-page document. -/
def OpenFacts.toSettings (n : Nat) (o : OpenFacts) : Doc.OpenSettings.Settings n :=
  ⟨o.layout, o.mode, o.dest.map (·.toDest n), o.prefs, o.title, o.issues⟩

/-- **Open settings come back from their wire form.** -/
theorem OpenFacts.toSettings_ofSettings {n : Nat} (s : Doc.OpenSettings.Settings n) :
    (ofSettings s).toSettings n = s := by
  obtain ⟨l, m, d, p, t, i⟩ := s
  cases d with
  | none => rfl
  | some d => simp [ofSettings, toSettings, DestFacts.toDest_ofDest]

/-! ### Layers configuration -/

/-- **One optional content group** on the wire (`Core.Doc.OptionalContent.Group`). -/
structure GroupFacts where
  /-- Its reference. -/
  key : Nat × Nat
  /-- Its `/Name`, raw bytes. -/
  name : List UInt8
  /-- It starts OFF by `/Usage /View /ViewState`. -/
  viewOff : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `GroupFacts`. -/
def groupFacts : Codec GroupFacts :=
  iso (pair natPair (pair rawBytes bool)) (fun g => (g.key, g.name, g.viewOff))
    (fun x => ⟨x.1, x.2.1, x.2.2⟩) (fun _ => rfl)

/-- Groups encode non-empty. -/
theorem groupFacts_ne (g : GroupFacts) : 0 < (groupFacts.enc g).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ (pair_ne_left _ _ nat_ne)) g

/-- **One `/Order` entry, flattened** (preorder): a group, or a node with its label and the
number of entries directly inside it (which follow it). -/
inductive OrderItem where
  /-- A group. -/
  | group (k : Nat × Nat)
  /-- A nested list with its label and its number of children. -/
  | node (label : Option (List UInt8)) (kids : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The payload of each `OrderItem` tag. -/
def OrderItemP : Nat → Type
  | 0 => Nat × Nat
  | 1 => Option (List UInt8) × Nat
  | _ => Empty

/-- The payload codec of each `OrderItem` tag. -/
def orderItemCs : (t : Nat) → Codec (OrderItemP t)
  | 0 => natPair
  | 1 => pair (option rawBytes) nat
  | t + 2 => reject (t + 2)

/-- `OrderItem`. -/
def orderItem : Codec OrderItem :=
  iso (sigma orderItemCs)
    (fun | .group k => ⟨0, k⟩ | .node l n => ⟨1, (l, n)⟩)
    (fun | ⟨0, k⟩ => .group k | ⟨1, (l, n)⟩ => .node l n | ⟨_ + 2, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- Order items encode non-empty. -/
theorem orderItem_ne (o : OrderItem) : 0 < (orderItem.enc o).size :=
  iso_ne _ _ _ _ (sigma_ne _) o

section OrderFlat
open Doc.OptionalContent (Order)

mutual
/-- The preorder items of one entry. -/
def flatOne : Order → List OrderItem
  | .group k => [.group k]
  | .node l ks => .node l ks.length :: flatList ks
/-- The preorder items of a list of entries. -/
def flatList : List Order → List OrderItem
  | [] => []
  | o :: os => flatOne o ++ flatList os
end

end OrderFlat

/-- Read `n` entries from preorder items (fuel `f`); returns the entries and the items left. -/
def parseN : Nat → Nat → List OrderItem →
    Option (List Doc.OptionalContent.Order × List OrderItem)
  | 0, _, _ => none
  | _ + 1, 0, xs => some ([], xs)
  | _ + 1, _ + 1, [] => none
  | f + 1, n + 1, .group k :: xs =>
    match parseN f n xs with
    | some (os, r) => some (.group k :: os, r)
    | none => none
  | f + 1, n + 1, .node l m :: xs =>
    match parseN f m xs with
    | none => none
    | some (kids, r) =>
      match parseN f n r with
      | some (os, r') => some (.node l kids :: os, r')
      | none => none

section OrderParse
open Doc.OptionalContent (Order)

mutual
/-- Parsing the items of an entry followed by those of a list gives them back. -/
theorem parseN_flatOne : ∀ (o : Order) (os : List Order) (rest : List OrderItem) (f : Nat),
    (flatOne o ++ flatList os).length < f →
    parseN f (os.length + 1) (flatOne o ++ flatList os ++ rest) = some (o :: os, rest)
  | .group k, os, rest, f + 1, h => by
    simp only [flatOne, List.cons_append, List.nil_append, List.length_cons] at h ⊢
    simp only [parseN, parseN_flatList os rest f (by omega)]
  | .node l ks, os, rest, f + 1, h => by
    simp only [flatOne, List.length_cons, List.cons_append, List.length_append] at h ⊢
    simp only [List.append_assoc]
    simp only [parseN, parseN_flatList ks (flatList os ++ rest) f (by omega),
      parseN_flatList os rest f (by omega)]
  | _, _, _, 0, h => by simp at h
termination_by o os => sizeOf o + sizeOf os
decreasing_by all_goals simp_wf <;> omega

/-- Parsing the items of a list of entries gives them back. -/
theorem parseN_flatList : ∀ (os : List Order) (rest : List OrderItem) (f : Nat),
    (flatList os).length < f → parseN f os.length (flatList os ++ rest) = some (os, rest)
  | [], rest, f + 1, _ => by simp [flatList, parseN]
  | o :: os, rest, f, h => by
    simp only [flatList] at h ⊢
    exact parseN_flatOne o os rest f h
  | [], _, 0, h => by simp at h
termination_by os => sizeOf os
decreasing_by all_goals simp_wf <;> omega
end

end OrderParse

/-- `/Order` flattened, behind a root header carrying the number of top-level entries. -/
def flatten (os : List Doc.OptionalContent.Order) : List OrderItem :=
  .node none os.length :: flatList os

/-- `/Order` of its flattened form (`[]` when malformed). -/
def unflatten : List OrderItem → List Doc.OptionalContent.Order
  | .node _ n :: rest =>
    match parseN (rest.length + 1) n rest with
    | some (os, []) => os
    | _ => []
  | _ => []

/-- **`/Order` comes back from its flattened form.** -/
theorem unflatten_flatten (os : List Doc.OptionalContent.Order) : unflatten (flatten os) = os := by
  have h := parseN_flatList os [] ((flatList os).length + 1) (by omega)
  simp only [List.append_nil] at h
  simp only [flatten, unflatten, h]

/-- **The layers configuration** on the wire (`Core.Doc.OptionalContent.Config`, task 13.13a):
the fields in order, `/Order` flattened (`flatten`). -/
structure LayersFacts where
  /-- The groups (`/OCGs`). -/
  groups : List GroupFacts
  /-- `/D /Name`. -/
  name : List UInt8
  /-- `/D /BaseState`. -/
  baseState : Doc.OptionalContent.BaseState
  /-- `/D /ON`. -/
  onList : List (Nat × Nat)
  /-- `/D /OFF`. -/
  offList : List (Nat × Nat)
  /-- `/D /Order`, flattened. -/
  order : List OrderItem
  /-- `/D /RBGroups`. -/
  rbGroups : List (List (Nat × Nat))
  /-- `/D /Locked`. -/
  locked : List (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A `/BaseState`. -/
def baseState : Codec Doc.OptionalContent.BaseState :=
  enum (fun | .on => 0 | .off => 1 | .unchanged => 2)
    (fun | 0 => some .on | 1 => some .off | 2 => some .unchanged | _ => none)
    (fun k => by cases k <;> rfl)

/-- A list of group keys. -/
def keys : Codec (List (Nat × Nat)) := list ocKey ocKey_ne

/-- `LayersFacts`. -/
def layersFacts : Codec LayersFacts :=
  iso (pair (list groupFacts groupFacts_ne) (pair rawBytes (pair baseState (pair keys (pair keys
      (pair (list orderItem orderItem_ne) (pair (list keys (list_ne _ _)) keys)))))))
    (fun c => (c.groups, c.name, c.baseState, c.onList, c.offList, c.order, c.rbGroups, c.locked))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)

/-- The wire form of a layers configuration. -/
def LayersFacts.ofConfig (c : Doc.OptionalContent.Config) : LayersFacts :=
  ⟨c.groups.map fun g => ⟨g.key, g.name, g.viewOff⟩, c.name, c.baseState, c.onList, c.offList,
    flatten c.order, c.rbGroups, c.locked⟩

/-- The layers configuration of a wire form. -/
def LayersFacts.toConfig (l : LayersFacts) : Doc.OptionalContent.Config :=
  ⟨l.groups.map fun g => ⟨g.key, g.name, g.viewOff⟩, l.name, l.baseState, l.onList, l.offList,
    unflatten l.order, l.rbGroups, l.locked⟩

/-- **A layers configuration comes back from its wire form.** -/
theorem LayersFacts.toConfig_ofConfig (c : Doc.OptionalContent.Config) :
    (ofConfig c).toConfig = c := by
  obtain ⟨gs, nm, bs, on, off, ord, rb, lk⟩ := c
  simp only [ofConfig, toConfig, List.map_map, unflatten_flatten]
  congr 1
  conv => rhs; rw [← List.map_id gs]
  apply List.map_congr_left
  intro g _
  rfl

/-! ### Attachments -/

deriving instance DecidableEq for Doc.Rect
deriving instance DecidableEq for Doc.Attachments.Attachment
deriving instance DecidableEq for Doc.Attachments.Icon
deriving instance DecidableEq for Doc.Attachments.Listing

/-- An exact rectangle (`Doc.Rect`): four decimals; corners out of order are `badValue`. -/
def rect : Codec Doc.Rect :=
  partialIso (pair decimal (pair decimal (pair decimal decimal)))
    (fun r => (r.llx, r.lly, r.urx, r.ury))
    (fun x => if hx : Doc.numLe x.1 x.2.2.1 = true then
        if hy : Doc.numLe x.2.1 x.2.2.2 = true then some ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hx, hy⟩
        else none
      else none)
    (fun r => by simp [r.hx, r.hy])

/-- Why an attachment has no stream. -/
def problem : Codec Doc.Attachments.Problem :=
  enum (fun | .notEmbedded => 0 | .badEF => 1 | .notAStream => 2)
    (fun | 0 => some .notEmbedded | 1 => some .badEF | 2 => some .notAStream | _ => none)
    (fun k => by cases k <;> rfl)

/-- One listed attachment (`Core.Doc.Attachments.Attachment`, every field). -/
def attachmentEntry : Codec Doc.Attachments.Attachment :=
  iso (pair string (pair string (pair (option string) (pair (option nat) (pair (option nat)
      (pair (option nat) (pair bool (pair (option string) (pair (option string)
      (pair (option string) (pair (option nat) (pair bool (pair (option nat)
      (pair (option natPair) (option problem)))))))))))))))
    (fun a => (a.name, a.fileName, a.desc, a.size, a.dl, a.stored, a.filtered, a.mime, a.created,
      a.modified, a.page, a.inTree, a.specNum, a.stream, a.problem))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)

/-- Attachments encode non-empty. -/
theorem attachmentEntry_ne (a : Doc.Attachments.Attachment) : 0 < (attachmentEntry.enc a).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ string_ne) a

/-- A file attachment annotation's icon. -/
def icon : Codec Doc.Attachments.Icon :=
  iso (pair nat (pair rect nat)) (fun i => (i.page, i.rect, i.entry))
    (fun x => ⟨x.1, x.2.1, x.2.2⟩) (fun _ => rfl)

/-- Icons encode non-empty. -/
theorem icon_ne (i : Doc.Attachments.Icon) : 0 < (icon.enc i).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ nat_ne) i

/-- **The attachments list** (`Core.Doc.Attachments.Listing`, as it is). -/
def listing : Codec Doc.Attachments.Listing :=
  iso (pair (list attachmentEntry attachmentEntry_ne) (pair (list icon icon_ne) (pair nat bool)))
    (fun l => (l.entries, l.icons, l.warnings, l.truncated))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun _ => rfl)

/-! ### Protection -/

/-- The signature state Save checks (`App.Save.SigState`). -/
inductive SigFacts where
  /-- No signature. -/
  | unsigned
  /-- Signed, not certified. -/
  | signed
  /-- Certified with `/DocMDP` permission level `p`. -/
  | certified (p : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The payload of each `SigFacts` tag. -/
def SigP : Nat → Type
  | 0 => Unit
  | 1 => Unit
  | 2 => Nat
  | _ => Empty

/-- The payload codec of each `SigFacts` tag. -/
def sigCs : (t : Nat) → Codec (SigP t)
  | 0 => unit
  | 1 => unit
  | 2 => nat
  | t + 3 => reject (t + 3)

/-- `SigFacts`. -/
def sigFacts : Codec SigFacts :=
  iso (sigma sigCs)
    (fun | .unsigned => ⟨0, ()⟩ | .signed => ⟨1, ()⟩ | .certified p => ⟨2, p⟩)
    (fun | ⟨0, _⟩ => .unsigned | ⟨1, _⟩ => .signed | ⟨2, p⟩ => .certified p | ⟨_ + 3, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- An encryption method. -/
def cryptMethod : Codec Crypt.Method :=
  enum (fun | .identity => 0 | .rc4 => 1 | .aesv2 => 2 | .aesv3 => 3)
    (fun | 0 => some .identity | 1 => some .rc4 | 2 => some .aesv2 | 3 => some .aesv3 | _ => none)
    (fun k => by cases k <;> rfl)

/-- **The protection state** Save checks (`App.Save.Protection`): the string and stream
encryption methods when the document is encrypted, and the signature state. -/
structure ProtectionFacts where
  /-- `/StrF` and `/StmF` methods, when encrypted. -/
  methods : Option (Crypt.Method × Crypt.Method) := none
  /-- The signature state. -/
  sig : SigFacts := .unsigned
  deriving DecidableEq, Repr, Inhabited

/-- `ProtectionFacts`. -/
def protectionFacts : Codec ProtectionFacts :=
  iso (pair (option (pair cryptMethod cryptMethod)) sigFacts) (fun p => (p.methods, p.sig))
    (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)

/-! ### Saved marks -/

deriving instance DecidableEq for App.Marks.Anchor
deriving instance DecidableEq for App.Marks.Kind
deriving instance DecidableEq for App.Marks.Mark

/-- A highlight colour. -/
def color : Codec App.Marks.Color :=
  enum (fun | .yellow => 0 | .green => 1 | .blue => 2 | .pink => 3 | .red => 4)
    (fun | 0 => some .yellow | 1 => some .green | 2 => some .blue | 3 => some .pink
         | 4 => some .red | _ => none)
    (fun k => by cases k <;> rfl)

/-- The payload of each anchor tag. -/
def AnchorP : Nat → Type
  | 0 => List Raster.Geom.Box
  | 1 => Raster.Geom.Pt
  | _ => Empty

/-- The payload codec of each anchor tag. -/
def anchorCs : (t : Nat) → Codec (AnchorP t)
  | 0 => list box box_ne
  | 1 => pt
  | t + 2 => reject (t + 2)

/-- A note's anchor. -/
def anchor : Codec App.Marks.Anchor :=
  iso (sigma anchorCs)
    (fun | .quads qs => ⟨0, qs⟩ | .point p => ⟨1, p⟩)
    (fun | ⟨0, qs⟩ => .quads qs | ⟨1, p⟩ => .point p | ⟨_ + 2, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- An RGB colour as three numbers. -/
def rgb : Codec App.Marks.Rgb := pair nat (pair nat nat)

/-- The payload of each mark kind tag. -/
def KindP : Nat → Type
  | 0 => List Raster.Geom.Box
  | 1 => String × App.Marks.Anchor
  | 2 => String × Raster.Geom.Pt × Nat × App.Marks.Rgb
  | 3 => List (List Raster.Geom.Pt) × Nat × Nat × App.Marks.Rgb
  | _ => Empty

/-- The payload codec of each mark kind tag. -/
def kindCs : (t : Nat) → Codec (KindP t)
  | 0 => list box box_ne
  | 1 => pair string anchor
  | 2 => pair string (pair pt (pair nat rgb))
  | 3 => pair (list (list pt pt_ne) (list_ne _ _)) (pair nat (pair nat rgb))
  | t + 4 => reject (t + 4)

/-- A mark's kind. -/
def kind : Codec App.Marks.Kind :=
  iso (sigma kindCs)
    (fun | .highlight qs => ⟨0, qs⟩ | .note t a => ⟨1, (t, a)⟩
         | .freeText t p s c => ⟨2, (t, p, s, c)⟩ | .ink ss w o c => ⟨3, (ss, w, o, c)⟩)
    (fun | ⟨0, qs⟩ => .highlight qs | ⟨1, (t, a)⟩ => .note t a
         | ⟨2, (t, p, s, c)⟩ => .freeText t p s c | ⟨3, (ss, w, o, c)⟩ => .ink ss w o c
         | ⟨_ + 4, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- **A mark** (`App.Marks.Mark`, as it is). -/
def mark : Codec App.Marks.Mark :=
  iso (pair nat (pair nat (pair color kind))) (fun m => (m.id, m.page, m.color, m.kind))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun _ => rfl)

/-- Marks encode non-empty. -/
theorem mark_ne (m : App.Marks.Mark) : 0 < (mark.enc m).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ nat_ne) m

/-- **One of our annotations in the file**, as the save's scan finds it (`App.Save.Entry`, the
input of `Save.edits`): the mark, its object reference (none: a direct dictionary), a
highlight's popup reference, its comment text, the comment's id and its `/CreationDate`. -/
structure SavedMark where
  /-- The mark as read. -/
  mark : App.Marks.Mark
  /-- Its object, when `/Annots` refers to it indirectly. -/
  ref : Option (Nat × Nat)
  /-- A highlight's `/Popup` object. -/
  popup : Option (Nat × Nat)
  /-- A highlight's comment text (empty for none). -/
  comment : String
  /-- The comment note's id (rule A11). -/
  commentId : Option Nat
  /-- `/CreationDate`. -/
  created : String
  deriving DecidableEq, Repr, Inhabited

/-- `SavedMark`. -/
def savedMark : Codec SavedMark :=
  iso (pair mark (pair (option natPair) (pair (option natPair) (pair string
      (pair (option nat) string)))))
    (fun e => (e.mark, e.ref, e.popup, e.comment, e.commentId, e.created))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl)

/-- Saved marks encode non-empty. -/
theorem savedMark_ne (e : SavedMark) : 0 < (savedMark.enc e).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ mark_ne) e

/-! ### The answer -/

/-- **The document facts** (task 13.13a): everything the shells read from the open document at
open, in one answer. The page count is `pages.length`. -/
structure DocFacts where
  /-- Per page: CropBox, `/Rotate`, label, `/Annots` count (task 13.59). -/
  pages : List PageFacts
  /-- The open settings. -/
  openSettings : OpenFacts
  /-- The layers configuration (`none`: no optional content). -/
  layers : Option LayersFacts
  /-- The attachments list. -/
  attachments : Doc.Attachments.Listing
  /-- The protection state. -/
  protection : ProtectionFacts
  /-- The saved-marks scan (`App.Save.scan`). -/
  saved : List SavedMark
  /-- The marks read back from the scan (`App.Save.readMarks`). -/
  marks : List App.Marks.Mark
  deriving DecidableEq

/-- `DocFacts`. -/
def docFacts : Codec DocFacts :=
  iso (pair (list pageFacts pageFacts_ne) (pair openFacts (pair (option layersFacts)
      (pair listing (pair protectionFacts (pair (list savedMark savedMark_ne)
      (list mark mark_ne)))))))
    (fun f => (f.pages, f.openSettings, f.layers, f.attachments, f.protection, f.saved, f.marks))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩)
    (fun _ => rfl)

/-! ### Task 13.59: other programs' annotations per page

The add-time cap check of both shells (`App.Marks.Store.capCheck`, rule A16) adds the store's
annotation dictionaries on a page (`Store.slotsByPage`: every mark Save writes, saved or new) to
the page's annotations that the store does not write. The facts give the latter as the page's
`/Annots` count minus the scanned entries of ours on that page and their popups: an unchanged or
superseded saved mark keeps its place in the list (`Save.edits`) and the store counts it in its
slots, a deleted one is removed by the writer and is no longer in the store. -/

/-- The `/Annots` elements of ours on page `p` that the saved-marks scan found (task 13.59):
each scanned entry, plus its `/Popup` when it has one (rule A3 writes the popup into the same
`/Annots`). -/
def DocFacts.oursOn (f : DocFacts) (p : Nat) : Nat :=
  f.saved.foldl (fun n e =>
    if e.mark.page == p then n + 1 + (if e.popup.isSome then 1 else 0) else n) 0

/-- **The annotations of page `p` that the store does not write** (task 13.59): the page's
`/Annots` count (`PageFacts.annots`, as the writer counts its original list) minus ours
(`oursOn`); 0 for a page the facts do not list. What the Tk viewer's `Viewer.othersOn` and the C
API's `FfiMarks.added` pass to the cap check. -/
def DocFacts.othersOn (f : DocFacts) (p : Nat) : Nat :=
  match f.pages[p]? with
  | some pg => pg.annots - f.oursOn p
  | none => 0

/-- Without saved marks of ours, every annotation of a page is another program's. -/
theorem DocFacts.othersOn_of_saved_nil (f : DocFacts) (h : f.saved = []) (p : Nat) :
    f.othersOn p = (f.pages[p]?.map (·.annots)).getD 0 := by
  unfold othersOn oursOn
  rw [h]
  cases f.pages[p]? <;> rfl

/-- Other programs' annotations never exceed the page's `/Annots` count. -/
theorem DocFacts.othersOn_le (f : DocFacts) (p : Nat) :
    f.othersOn p ≤ (f.pages[p]?.map (·.annots)).getD 0 := by
  unfold othersOn
  cases f.pages[p]? <;> simp

/-! ### Task 13.13b: save, strict check and preview

The marks store travels as it is (`App.Marks.Store`: the marks, the next id, the ids of the
saved marks and the saved marks as they are in the file); id lists as lists of numbers. -/

deriving instance DecidableEq for App.Marks.Store

/-- **A marks store** (`App.Marks.Store`, as it is). -/
def store : Codec App.Marks.Store :=
  iso (pair (list mark mark_ne) (pair nat (pair (list nat nat_ne) (list mark mark_ne))))
    (fun s => (s.marks.toList, s.nextId, s.saved, s.base))
    (fun x => ⟨x.1.toArray, x.2.1, x.2.2.1, x.2.2.2⟩)
    (fun s => by cases s; simp)

/-- A list of mark ids. -/
def ids : Codec (List Nat) := list nat nat_ne

/-! ### Task 14.9: signature verdicts

The worker answers `verifySigs` with the verdicts of `Api.verifySignatures` in a **wire form**,
`WireVerdict`, made by the pure projection `WireVerdict.ofVerdict` (the in-process verdict and the
worker's answer are compared on it, field for field: `Serve.answer_verifySigs` and the `worker`
suite). Every status the core reports with plain data (container, digest, signature, ESS, key
match, revocation, weak-algorithm warnings, the claimed signing time, the summary) travels as it
is; what holds parsed structures is projected to what the shells show:

* a `/ByteRange` or coverage flaw: its tag (`Coverage.Flaw.tag`) and, for a prefix that does not
  open strictly, the core error's message (`Api.pdfMessage`);
* the chain (`X509.ChainResult`): its status, the reason's English text (`Verify.reasonText`) and
  the **display subjects** of the path, signer first (`X509.Name.render`) — never certificates;
* a trailer change (task 14.19): the key and the signed and displayed values as text
  (`Coverage.valueText`, as `TrailerChange.text` writes them);
* the signer's display name: the common name of the path's first certificate, beside the whole
  rendered subject (`signer`).

The bytes after the covered prefix (task 14.20, `trailing`) and the change list travel as they
are. The texts the shells show are pure functions of the wire form that agree with the core's:
`ofVerdict_summary`, `ofVerdict_headline`, `ofVerdict_notes`, `ofVerdict_fieldText`,
`WireTrailerChange.ofChange_text`; and a wire verdict whose summary is valid shows every check
passed and a trusted chain (`ofVerdict_valid`, from `Verify.summary_valid`). -/

deriving instance DecidableEq for Sig.Verify.Summary

/-- `ChangeKind` (added, changed, freed after signing). -/
def changeKind : Codec Sig.Coverage.ChangeKind :=
  enum (fun | .added => 0 | .changed => 1 | .freed => 2)
    (fun | 0 => some .added | 1 => some .changed | 2 => some .freed | _ => none)
    (fun k => by cases k <;> rfl)

/-- A changed object: its number and how it changed. -/
def change : Codec (Nat × Sig.Coverage.ChangeKind) := pair nat changeKind

/-- Changes encode non-empty. -/
theorem change_ne (c : Nat × Sig.Coverage.ChangeKind) : 0 < (change.enc c).size :=
  pair_ne_left _ _ nat_ne c

/-- A compared trailer key (`/Root`, `/Encrypt`, `/Info`). -/
def trailerKey : Codec Sig.Coverage.TrailerKey :=
  enum (fun | .root => 0 | .encrypt => 1 | .info => 2)
    (fun | 0 => some .root | 1 => some .encrypt | 2 => some .info | _ => none)
    (fun k => by cases k <;> rfl)

/-- Trailer keys encode non-empty. -/
theorem trailerKey_ne (k : Sig.Coverage.TrailerKey) : 0 < (trailerKey.enc k).size :=
  enum_ne _ _ _ k

/-- A chain status. -/
def chainStatus : Codec Sig.X509.ChainStatus :=
  enum (fun | .trusted => 0 | .untrusted => 1 | .expired => 2 | .incomplete => 3
            | .unsupported => 4)
    (fun | 0 => some .trusted | 1 => some .untrusted | 2 => some .expired | 3 => some .incomplete
         | 4 => some .unsupported | _ => none)
    (fun k => by cases k <;> rfl)

/-- The revocation status (always `notChecked`). -/
def revocation : Codec Sig.Verify.Revocation :=
  enum (fun | .notChecked => 0) (fun | 0 => some .notChecked | _ => none)
    (fun k => by cases k <;> rfl)

/-- The payload of each tag of a status whose constructors carry nothing or one reason: tag `t`
carries a `String` when the `t`-th flag of the list is `true`, else nothing (`Unit`); tags past
the list are invalid. -/
def TxtP : List Bool → Nat → Type
  | [], _ => Empty
  | b :: _, 0 => cond b String Unit
  | _ :: bs, t + 1 => TxtP bs t

/-- The payload codec of `TxtP` (`k`: the tags before the list's first, so that an unknown tag
is reported as received). -/
def txtCs : (k : Nat) → (bs : List Bool) → (t : Nat) → Codec (TxtP bs t)
  | k, [], t => reject (k + t)
  | _, true :: _, 0 => string
  | _, false :: _, 0 => unit
  | k, _ :: bs, t + 1 => txtCs (k + 1) bs t

/-- The container status. -/
def cmsStatus : Codec Sig.Verify.CmsStatus :=
  iso (sigma (txtCs 0 [false, true, true, false]))
    (fun | .ok => ⟨0, ()⟩ | .invalid w => ⟨1, w⟩ | .unsupported w => ⟨2, w⟩
         | .notChecked => ⟨3, ()⟩)
    (fun | ⟨0, _⟩ => .ok | ⟨1, w⟩ => .invalid w | ⟨2, w⟩ => .unsupported w
         | ⟨3, _⟩ => .notChecked | ⟨_ + 4, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- The digest status. -/
def digestStatus : Codec Sig.Verify.DigestStatus :=
  iso (sigma (txtCs 0 [false, false, false, true, false]))
    (fun | .ok => ⟨0, ()⟩ | .inSignature => ⟨1, ()⟩ | .mismatch => ⟨2, ()⟩
         | .unsupported w => ⟨3, w⟩ | .notChecked => ⟨4, ()⟩)
    (fun | ⟨0, _⟩ => .ok | ⟨1, _⟩ => .inSignature | ⟨2, _⟩ => .mismatch
         | ⟨3, w⟩ => .unsupported w | ⟨4, _⟩ => .notChecked | ⟨_ + 5, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- The signature status. -/
def signatureStatus : Codec Sig.Verify.SignatureStatus :=
  iso (sigma (txtCs 0 [false, true, true, false]))
    (fun | .ok => ⟨0, ()⟩ | .invalid w => ⟨1, w⟩ | .unsupported w => ⟨2, w⟩
         | .notChecked => ⟨3, ()⟩)
    (fun | ⟨0, _⟩ => .ok | ⟨1, w⟩ => .invalid w | ⟨2, w⟩ => .unsupported w
         | ⟨3, _⟩ => .notChecked | ⟨_ + 4, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- The ESS signing-certificate check. -/
def essCheck : Codec Sig.Cms.EssCheck :=
  iso (sigma (txtCs 0 [false, false, true, true]))
    (fun | .absent => ⟨0, ()⟩ | .ok => ⟨1, ()⟩ | .mismatch w => ⟨2, w⟩
         | .unsupported w => ⟨3, w⟩)
    (fun | ⟨0, _⟩ => .absent | ⟨1, _⟩ => .ok | ⟨2, w⟩ => .mismatch w
         | ⟨3, w⟩ => .unsupported w | ⟨_ + 4, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- The key match. -/
def keyMatch : Codec Sig.Verify.KeyMatch :=
  iso (sigma (txtCs 0 [false, false, true]))
    (fun | .same => ⟨0, ()⟩ | .different => ⟨1, ()⟩ | .unknown w => ⟨2, w⟩)
    (fun | ⟨0, _⟩ => .same | ⟨1, _⟩ => .different | ⟨2, w⟩ => .unknown w
         | ⟨_ + 3, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- The payload of each weak-algorithm warning tag. -/
def WarningP : Nat → Type
  | 0 => Unit
  | 1 => Nat
  | 2 => Nat × Nat
  | _ => Empty

/-- The payload codec of each warning tag. -/
def warningCs : (t : Nat) → Codec (WarningP t)
  | 0 => unit
  | 1 => nat
  | 2 => pair nat nat
  | t + 3 => reject (t + 3)

/-- A weak-algorithm warning. -/
def warning : Codec Sig.Verify.Warning :=
  iso (sigma warningCs)
    (fun | .sha1Digest => ⟨0, ()⟩ | .sha1Certificate i => ⟨1, i⟩ | .weakRsaKey i b => ⟨2, (i, b)⟩)
    (fun | ⟨0, _⟩ => .sha1Digest | ⟨1, i⟩ => .sha1Certificate i | ⟨2, (i, b)⟩ => .weakRsaKey i b
         | ⟨_ + 3, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- Warnings encode non-empty. -/
theorem warning_ne (w : Sig.Verify.Warning) : 0 < (warning.enc w).size :=
  iso_ne _ _ _ _ (sigma_ne _) w

/-- The claimed signing time (`SigningTime`: GeneralizedTime or UTCTime, the text). -/
def signingTime : Codec Sig.Cms.SigningTime :=
  iso (pair bool string) (fun t => (t.generalized, t.text)) (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)

/-- The payload of each summary tag. -/
def SummaryP : Nat → Type
  | 0 => Unit
  | 1 => Nat
  | 2 => List Sig.Coverage.TrailerKey × Nat
  | 3 => Nat
  | 4 => String
  | 5 => Option Sig.X509.ChainStatus × String
  | 6 => String
  | _ => Empty

/-- The payload codec of each summary tag. -/
def summaryCs : (t : Nat) → Codec (SummaryP t)
  | 0 => unit
  | 1 => nat
  | 2 => pair (list trailerKey trailerKey_ne) nat
  | 3 => nat
  | 4 => string
  | 5 => pair (option chainStatus) string
  | 6 => string
  | t + 7 => reject (t + 7)

/-- **The summary** (`Verify.Summary`, as it is: its kind and data; the shells show
`Summary.text`). -/
def summary : Codec Sig.Verify.Summary :=
  iso (sigma summaryCs)
    (fun | .validWhole => ⟨0, ()⟩ | .validChanged n => ⟨1, n⟩ | .validTrailer ks n => ⟨2, (ks, n)⟩
         | .validUnshown n => ⟨3, n⟩ | .invalid w => ⟨4, w⟩ | .notTrusted s w => ⟨5, (s, w)⟩
         | .unsupported w => ⟨6, w⟩)
    (fun | ⟨0, _⟩ => .validWhole | ⟨1, n⟩ => .validChanged n | ⟨2, (ks, n)⟩ => .validTrailer ks n
         | ⟨3, n⟩ => .validUnshown n | ⟨4, w⟩ => .invalid w | ⟨5, (s, w)⟩ => .notTrusted s w
         | ⟨6, w⟩ => .unsupported w | ⟨_ + 7, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- **The `/ByteRange` check on the wire** (`Verify.RangeStatus` with the flaw as text). -/
inductive WireRange where
  /-- Well formed: `[0 a b c]`. -/
  | ok (a b c : Nat)
  /-- Not well formed: the flaw's tag (`Coverage.Flaw.tag`) and detail (the core error of a
  prefix that does not open strictly; empty otherwise). -/
  | bad (tag detail : String)
  deriving DecidableEq, Repr, Inhabited

/-- Whether the ByteRange is well formed. -/
def WireRange.isOk : WireRange → Bool
  | .ok .. => true
  | .bad .. => false

/-- The payload of each range tag. -/
def RangeP : Nat → Type
  | 0 => Nat × Nat × Nat
  | 1 => String × String
  | _ => Empty

/-- The payload codec of each range tag. -/
def rangeCs : (t : Nat) → Codec (RangeP t)
  | 0 => pair nat (pair nat nat)
  | 1 => pair string string
  | t + 2 => reject (t + 2)

/-- `WireRange`. -/
def wireRange : Codec WireRange :=
  iso (sigma rangeCs)
    (fun | .ok a b c => ⟨0, (a, b, c)⟩ | .bad t d => ⟨1, (t, d)⟩)
    (fun | ⟨0, (a, b, c)⟩ => .ok a b c | ⟨1, (t, d)⟩ => .bad t d | ⟨_ + 2, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- **The coverage on the wire** (`Verify.CoverageStatus` with the flaw as text). -/
inductive WireCoverage where
  /-- Revisions `0..covered-1` of `sections`, and the objects changed after signing. -/
  | ok (covered sections : Nat) (changes : List (Nat × Sig.Coverage.ChangeKind))
  /-- The prefix is not a complete revision: the flaw's tag and detail. -/
  | bad (tag detail : String)
  /-- Not checked (the ByteRange is not well formed). -/
  | notChecked
  deriving DecidableEq, Repr, Inhabited

/-- Whether the coverage was established. -/
def WireCoverage.isOk : WireCoverage → Bool
  | .ok .. => true
  | _ => false

/-- The payload of each coverage tag. -/
def CoverageP : Nat → Type
  | 0 => Nat × Nat × List (Nat × Sig.Coverage.ChangeKind)
  | 1 => String × String
  | 2 => Unit
  | _ => Empty

/-- The payload codec of each coverage tag. -/
def coverageCs : (t : Nat) → Codec (CoverageP t)
  | 0 => pair nat (pair nat (list change change_ne))
  | 1 => pair string string
  | 2 => unit
  | t + 3 => reject (t + 3)

/-- `WireCoverage`. -/
def wireCoverage : Codec WireCoverage :=
  iso (sigma coverageCs)
    (fun | .ok k n ch => ⟨0, (k, n, ch)⟩ | .bad t d => ⟨1, (t, d)⟩ | .notChecked => ⟨2, ()⟩)
    (fun | ⟨0, (k, n, ch)⟩ => .ok k n ch | ⟨1, (t, d)⟩ => .bad t d | ⟨2, _⟩ => .notChecked
         | ⟨_ + 3, e⟩ => e.elim)
    (fun x => by cases x <;> rfl)

/-- **The chain on the wire** (`X509.ChainResult` without certificates). -/
structure WireChain where
  /-- The status. -/
  status : Sig.X509.ChainStatus
  /-- The reason, in English (`Verify.reasonText`). -/
  reason : String
  /-- The display subjects of the path, signer first (`X509.Name.render`); it ends with the
  anchor when one was reached. -/
  path : List String
  deriving DecidableEq, Repr, Inhabited

/-- `WireChain`. -/
def wireChain : Codec WireChain :=
  iso (pair chainStatus (pair string (list string string_ne)))
    (fun c => (c.status, c.reason, c.path)) (fun x => ⟨x.1, x.2.1, x.2.2⟩) (fun _ => rfl)

/-- **A trailer change on the wire** (task 14.19; `Coverage.TrailerChange` with the values as
text). -/
structure WireTrailerChange where
  /-- The entry (`/Root`, `/Encrypt`, `/Info`). -/
  key : Sig.Coverage.TrailerKey
  /-- Its value when signed (`Coverage.valueText`: `absent`, or the object as PDF syntax). -/
  signed : String
  /-- Its value in the displayed document. -/
  now : String
  deriving DecidableEq, Repr

/-- `WireTrailerChange`. -/
def wireTrailerChange : Codec WireTrailerChange :=
  iso (pair trailerKey (pair string string)) (fun c => (c.key, c.signed, c.now))
    (fun x => ⟨x.1, x.2.1, x.2.2⟩) (fun _ => rfl)

/-- Trailer changes encode non-empty. -/
theorem wireTrailerChange_ne (c : WireTrailerChange) : 0 < (wireTrailerChange.enc c).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ trailerKey_ne) c

/-- **The verdict for one signature field on the wire** (task 14.9): what the shells show (the
badge and the details panel, task 14.10). Made from a `Verify.SigVerdict` by
`WireVerdict.ofVerdict`. -/
structure WireVerdict where
  /-- The field's partial name `/T` (raw PDF text string bytes; `fieldText` decodes it). -/
  fieldName : Option ByteArray
  /-- The page (0-based) of the field's widget. -/
  page : Option Nat
  /-- The `/SubFilter` name. -/
  subFilter : Option String
  /-- The overall status (`SigVerdict.summary`; `summaryText` is its English line). -/
  summary : Sig.Verify.Summary
  /-- The ByteRange check. -/
  byteRange : WireRange
  /-- Coverage: revisions 0..i of n (`covered`, `sections`) and the changes after signing. -/
  coverage : WireCoverage
  /-- The container check. -/
  cms : Sig.Verify.CmsStatus
  /-- The digest check. -/
  digest : Sig.Verify.DigestStatus
  /-- The signature check. -/
  signature : Sig.Verify.SignatureStatus
  /-- The ESS signing-certificate check. -/
  ess : Sig.Cms.EssCheck
  /-- Whether the key used is the signer certificate's. -/
  keyMatch : Sig.Verify.KeyMatch
  /-- The chain: status, reason, display subjects (none: no signer certificate). -/
  chain : Option WireChain
  /-- Revocation: always `notChecked`. -/
  revocation : Sig.Verify.Revocation
  /-- The signing time **the signer claims** in the signed attributes (**unverified**). -/
  signingTime : Option Sig.Cms.SigningTime
  /-- The signature dictionary's `/M` (raw bytes; the signer's claim, **unverified**). -/
  dictTime : Option ByteArray
  /-- The signer certificate's subject, rendered. -/
  signer : Option String
  /-- The signer's display name: the common name (CN) of the chain path's first certificate. -/
  signerName : Option String
  /-- Weak-algorithm notes. -/
  warnings : List Sig.Verify.Warning
  /-- The trailer entries changed after signing (task 14.19). -/
  trailerChanges : List WireTrailerChange
  /-- Bytes after the covered prefix that no displayed revision accounts for, `0` when only
  whitespace follows it (task 14.20). -/
  trailing : Nat
  deriving DecidableEq, Inhabited

/-- `WireVerdict`: its twenty fields one after the other. -/
def wireVerdict : Codec WireVerdict :=
  iso (pair (option bytes) (pair (option nat) (pair (option string) (pair summary
      (pair wireRange (pair wireCoverage (pair cmsStatus (pair digestStatus
      (pair signatureStatus (pair essCheck (pair keyMatch (pair (option wireChain)
      (pair revocation (pair (option signingTime) (pair (option bytes) (pair (option string)
      (pair (option string) (pair (list warning warning_ne)
      (pair (list wireTrailerChange wireTrailerChange_ne) nat)))))))))))))))))))
    (fun v => (v.fieldName, v.page, v.subFilter, v.summary, v.byteRange, v.coverage, v.cms,
      v.digest, v.signature, v.ess, v.keyMatch, v.chain, v.revocation, v.signingTime, v.dictTime,
      v.signer, v.signerName, v.warnings, v.trailerChanges, v.trailing))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)

/-- Verdicts encode non-empty. -/
theorem wireVerdict_ne (v : WireVerdict) : 0 < (wireVerdict.enc v).size :=
  iso_ne _ _ _ _ (pair_ne_left _ _ (option_ne _)) v

/-! #### The projection -/

/-- The detail of a flaw: the core error's message for a prefix that does not open strictly,
empty for the others (whose tag says everything). -/
def flawDetail : Sig.Coverage.Flaw → String
  | .prefixNotStrict e => Api.pdfMessage e
  | _ => ""

/-- The wire form of a ByteRange check. -/
def WireRange.ofStatus : Sig.Verify.RangeStatus → WireRange
  | .ok a b c => .ok a b c
  | .bad f => .bad f.tag (flawDetail f)

/-- The wire form of a coverage status. -/
def WireCoverage.ofStatus : Sig.Verify.CoverageStatus → WireCoverage
  | .ok k n ch => .ok k n ch
  | .bad f => .bad f.tag (flawDetail f)
  | .notChecked => .notChecked

/-- The wire form of a chain: status, reason text, display subjects. -/
def WireChain.ofResult (c : Sig.X509.ChainResult) : WireChain :=
  ⟨c.status, Sig.Verify.reasonText c.reason, c.path.map (·.subject.render)⟩

/-- The wire form of a trailer change. -/
def WireTrailerChange.ofChange (c : Sig.Coverage.TrailerChange) : WireTrailerChange :=
  ⟨c.key, Sig.Coverage.valueText c.signed, Sig.Coverage.valueText c.now⟩

/-- `trailer /Root: 1 0 R → 11 0 R`. -/
def WireTrailerChange.text (c : WireTrailerChange) : String :=
  s!"trailer {c.key.text}: {c.signed} → {c.now}"

/-- The wire form shows the core's text of a trailer change. -/
theorem WireTrailerChange.ofChange_text (c : Sig.Coverage.TrailerChange) :
    (ofChange c).text = c.text := rfl

/-- **The projection** `SigVerdict → WireVerdict` (pure): what the worker sends for a verdict.
The data the core reports as plain values is copied; flaws, the chain and trailer changes are
projected (see the section doc). -/
def WireVerdict.ofVerdict (v : Sig.Verify.SigVerdict) : WireVerdict :=
  { fieldName := v.fieldName, page := v.page, subFilter := v.subFilter, summary := v.summary,
    byteRange := .ofStatus v.byteRange, coverage := .ofStatus v.coverage, cms := v.cms,
    digest := v.digest, signature := v.signature, ess := v.ess, keyMatch := v.keyMatch,
    chain := v.chain.map WireChain.ofResult, revocation := v.revocation,
    signingTime := v.signingTime, dictTime := v.dictTime, signer := v.signer,
    signerName := (v.chain.bind (·.path.head?)).bind (·.subject.commonName?),
    warnings := v.warnings, trailerChanges := v.trailerChanges.map WireTrailerChange.ofChange,
    trailing := v.trailing }

/-- The summary as one English line. -/
def WireVerdict.summaryText (v : WireVerdict) : String := v.summary.text

/-- The headline the viewers show: the summary, then "revocation not checked"
(`SigVerdict.headline`). -/
def WireVerdict.headline (v : WireVerdict) : String :=
  v.summary.text ++ "; revocation not checked"

/-- The notes every verdict carries (`SigVerdict.notes`): revocation not checked, the claimed
signing time is unverified, what chain building never checks, the warnings. -/
def WireVerdict.notes (v : WireVerdict) : List String :=
  ["revocation not checked"] ++
  (if v.signingTime.isSome || v.dictTime.isSome then
    ["the signing time is the signer's claim (not verified)"] else []) ++
  ["not checked: " ++ ", ".intercalate Sig.X509.uncheckedAspects] ++
  v.warnings.map Sig.Verify.Warning.text

/-- The field name decoded as a PDF text string (`Api.SigVerdict.fieldText`). -/
def WireVerdict.fieldText (v : WireVerdict) : Option String := v.fieldName.map Api.textStringOf

/-- The dictionary's `/M` as text (bytes as Latin-1; the signer's claim, unverified). -/
def WireVerdict.dictTimeText (v : WireVerdict) : Option String :=
  v.dictTime.map fun b => String.ofList (b.toList.map fun x => Char.ofNat x.toNat)

/-- The projection keeps the summary. -/
theorem WireVerdict.ofVerdict_summary (v : Sig.Verify.SigVerdict) :
    (ofVerdict v).summary = v.summary := rfl

/-- The wire form's headline is the core's. -/
theorem WireVerdict.ofVerdict_headline (v : Sig.Verify.SigVerdict) :
    (ofVerdict v).headline = v.headline := rfl

/-- The wire form's notes are the core's (revocation not checked, the signing time unverified,
the unchecked aspects, the warnings). -/
theorem WireVerdict.ofVerdict_notes (v : Sig.Verify.SigVerdict) :
    (ofVerdict v).notes = v.notes := rfl

/-- The wire form's field name is the API's. -/
theorem WireVerdict.ofVerdict_fieldText (v : Sig.Verify.SigVerdict) :
    (ofVerdict v).fieldText = Api.SigVerdict.fieldText v := rfl

/-- **A valid wire verdict shows every check passed** (from `Verify.summary_valid`): when the
summary the shells show is valid, the wire form's ByteRange and coverage are established, the
container, digest, signature, ESS and key checks passed, and the chain is trusted. -/
theorem WireVerdict.ofVerdict_valid (v : Sig.Verify.SigVerdict)
    (h : (ofVerdict v).summary.isValid = true) :
    (ofVerdict v).byteRange.isOk = true ∧ (ofVerdict v).coverage.isOk = true ∧
      (ofVerdict v).cms = .ok ∧ (ofVerdict v).digest.isOk = true ∧ (ofVerdict v).signature = .ok ∧
      Sig.Verify.essOk (ofVerdict v).ess = true ∧ (ofVerdict v).keyMatch = .same ∧
      ∃ c, (ofVerdict v).chain = some c ∧ c.status = .trusted := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, c, hc, hs⟩ := Sig.Verify.summary_valid v h
  refine ⟨?_, ?_, h3, h4, h5, h6, h7, WireChain.ofResult c, ?_, hs⟩
  · simp only [ofVerdict]
    cases hb : v.byteRange <;> simp_all [Sig.Verify.RangeStatus.isOk, WireRange.ofStatus,
      WireRange.isOk]
  · simp only [ofVerdict]
    cases hb : v.coverage <;> simp_all [Sig.Verify.CoverageStatus.isOk, WireCoverage.ofStatus,
      WireCoverage.isOk]
  · simp [ofVerdict, hc]

/-! #### The request's anchors -/

/-- The total size of a list of anchors (the sum of their DER sizes). -/
def anchorBytes (as : List ByteArray) : Nat := (as.map ByteArray.size).sum

/-- **The anchors of a `verifySigs` request are within the limits** (task 14.9): at most
`Limits.maxSigAnchors` certificates of at most `Limits.maxSigAnchorBytes` bytes in all. The
client sends no request beyond them (`Client.Session.verifySigs`), the worker refuses one
(`Serve.sigAnswerOf`). -/
def anchorsOk (l : Limits) (as : List ByteArray) : Bool :=
  decide (as.length ≤ l.maxSigAnchors) && decide (anchorBytes as ≤ l.maxSigAnchorBytes)

/-- The refusal of anchors beyond the limits. -/
def anchorsRefusal (l : Limits) (as : List ByteArray) : String :=
  s!"{as.length} trust anchors of {anchorBytes as} bytes exceed the limits \
    ({l.maxSigAnchors} anchors, {l.maxSigAnchorBytes} bytes)"

/-! ## Requests and responses -/

/-- **A request** from the client (the GUI) to the worker. The worker holds at most one open
document; every request but `openDoc` and `quit` refers to it. -/
inductive Request where
  /-- Open a document from its **bytes** (never a path); `allowRepair := false` is strict
  mode (`SafePdf.Api.OpenOptions`). Answered by `docInfo` or `error`. -/
  | openDoc (bytes : ByteArray) (allowRepair : Bool)
  /-- The open document's page count and flags. Answered by `docInfo`. -/
  | info
  /-- Page `page` (0-based): label and displayed size. Answered by `pageInfo`. -/
  | pageInfo (page : Nat)
  /-- Render page `page` at `zoom` pixels per point with an extra clockwise rotation of
  `rotation` quarter turns, under the layers state `oc` (task 12.2d; `none`: the document's
  default configuration). Answered by `image`. -/
  | render (page : Nat) (zoom : Rat) (rotation : Nat) (oc : Option Doc.OptionalContent.State)
  /-- The text and glyphs of page `page` (with annotation text when `withAnnots`). Answered by
  `text`. -/
  | text (page : Nat) (withAnnots : Bool)
  /-- The outline. Answered by `outline`. -/
  | outline
  /-- The links of page `page`. Answered by `links`. -/
  | links (page : Nat)
  /-- End the worker. Answered by `bye`. -/
  | quit
  /-- Task 12.2d: the selection and search index of page `page` (the viewer's text: page and
  annotations, CropBox and clip filtering, under the layers state `oc`). Answered by
  `pageIndex`. -/
  | pageIndex (page : Nat) (oc : Option Doc.OptionalContent.State)
  /-- Task 12.2d: the links of page `page` as the viewer reads them (`App.Links.pageLinks`).
  Answered by `viewLinks`. -/
  | viewLinks (page : Nat)
  /-- Task 13.13a: the document facts the shells read at open (`DocFacts`). Answered by
  `docFacts` (or `error`). -/
  | docFacts
  /-- Task 13.13a: the decoded bytes of attachment `index` of the attachments list
  (`Core.Doc.Attachments.decode`, at most `Limits.maxDecodedStreamBytes`). Answered by
  `attachment` or `error .pageFailed`. -/
  | attachment (index : Nat)
  /-- Task 13.13b: **build the Save** of `store` on the open document (`App.Save.build`: the
  plan, the protection policy's refusal, the writer with the AES IV seed `ivSeed` — chosen by
  the GUI, never by the worker — the C7 prefix check, the strict reopen and the read-back), dated
  `date` (the GUI's clock). Answered by `saveUpdate` (the update only: the GUI appends it to
  the bytes it read) or `error .pageFailed` with `Save.build`'s message. -/
  | saveBuild (store : App.Marks.Store) (date : String) (ivSeed : ByteArray)
  /-- Task 13.13b: **the strict check** of a Save's output `bytes` (the GUI's
  `bytes ++ update`; meant for a fresh worker, it needs no open document and leaves the
  worker's document as it is): the strict reopen and the read-back of the marks against
  `store` and the plan's `written` and `gone` ids (`App.Save.checkOutput`, the tail of
  `Save.build`). Answered by `checked` (the marks read back) or `error .pageFailed` with the
  refusal message. -/
  | strictCheck (bytes : ByteArray) (store : App.Marks.Store) (written gone : List Nat)
  /-- Task 13.13b: **the preview** of `store`'s changes to saved marks on the open document
  (`App.Save.preview`, dated `date`). Answered by `preview` (the update only, or none when no
  saved mark changed) or `error .pageFailed`. -/
  | preview (store : App.Marks.Store) (date : String)
  /-- Task 14.9: **verify the signatures** of the open document (`Api.verifySignatures` on its
  bytes) with the trust anchors `anchors` (DER certificates, chosen by the GUI: the user's anchor
  directory or Keychain export; at most `Limits.maxSigAnchors` of at most
  `Limits.maxSigAnchorBytes` bytes in all, `anchorsOk`) at the time `now` (seconds since the Unix
  epoch, the GUI's clock): the worker reads no store, environment or clock. Answered by
  `sigVerdicts` (the projected verdicts, `WireVerdict.ofVerdict`), `sigNotVerified` (the file
  does not open strictly: no verdict) or `error .pageFailed` (anchors beyond the limits). -/
  | verifySigs (anchors : List ByteArray) (now : Int)
  deriving DecidableEq, Inhabited

/-- The payload of each request tag (tag 0 and tags above 16 are invalid). -/
def RequestP : Nat → Type
  | 1 => ByteArray × Bool
  | 2 => Unit
  | 3 => Nat
  | 4 => Nat × Rat × Nat × Option Doc.OptionalContent.State
  | 5 => Nat × Bool
  | 6 => Unit
  | 7 => Nat
  | 8 => Unit
  | 9 => Nat × Option Doc.OptionalContent.State
  | 10 => Nat
  | 11 => Unit
  | 12 => Nat
  | 13 => App.Marks.Store × String × ByteArray
  | 14 => ByteArray × App.Marks.Store × List Nat × List Nat
  | 15 => App.Marks.Store × String
  | 16 => List ByteArray × Int
  | _ => Empty

/-- The payload codec of each request tag. -/
def requestCs : (t : Nat) → Codec (RequestP t)
  | 0 => reject 0
  | 1 => pair bytes bool
  | 2 => unit
  | 3 => nat
  | 4 => pair nat (pair rat (pair nat (option ocState)))
  | 5 => pair nat bool
  | 6 => unit
  | 7 => nat
  | 8 => unit
  | 9 => pair nat (option ocState)
  | 10 => nat
  | 11 => unit
  | 12 => nat
  | 13 => pair store (pair string bytes)
  | 14 => pair bytes (pair store (pair ids ids))
  | 15 => pair store string
  | 16 => pair (list bytes bytes_ne) int
  | t + 17 => reject (t + 17)

/-- `Request` as a tagged payload. -/
def Request.toSig : Request → (t : Nat) × RequestP t
  | .openDoc b r => ⟨1, (b, r)⟩
  | .info => ⟨2, ()⟩
  | .pageInfo i => ⟨3, i⟩
  | .render i z r oc => ⟨4, (i, z, r, oc)⟩
  | .text i a => ⟨5, (i, a)⟩
  | .outline => ⟨6, ()⟩
  | .links i => ⟨7, i⟩
  | .quit => ⟨8, ()⟩
  | .pageIndex i oc => ⟨9, (i, oc)⟩
  | .viewLinks i => ⟨10, i⟩
  | .docFacts => ⟨11, ()⟩
  | .attachment i => ⟨12, i⟩
  | .saveBuild s d v => ⟨13, (s, d, v)⟩
  | .strictCheck b s w g => ⟨14, (b, s, w, g)⟩
  | .preview s d => ⟨15, (s, d)⟩
  | .verifySigs as t => ⟨16, (as, t)⟩

/-- The inverse of `Request.toSig`. -/
def Request.ofSig : (t : Nat) × RequestP t → Request
  | ⟨0, e⟩ => e.elim
  | ⟨1, (b, r)⟩ => .openDoc b r
  | ⟨2, _⟩ => .info
  | ⟨3, i⟩ => .pageInfo i
  | ⟨4, (i, z, r, oc)⟩ => .render i z r oc
  | ⟨5, (i, a)⟩ => .text i a
  | ⟨6, _⟩ => .outline
  | ⟨7, i⟩ => .links i
  | ⟨8, _⟩ => .quit
  | ⟨9, (i, oc)⟩ => .pageIndex i oc
  | ⟨10, i⟩ => .viewLinks i
  | ⟨11, _⟩ => .docFacts
  | ⟨12, i⟩ => .attachment i
  | ⟨13, (s, d, v)⟩ => .saveBuild s d v
  | ⟨14, (b, s, w, g)⟩ => .strictCheck b s w g
  | ⟨15, (s, d)⟩ => .preview s d
  | ⟨16, (as, t)⟩ => .verifySigs as t
  | ⟨_ + 17, e⟩ => e.elim

/-- **The request codec**: one tag byte, then the fields. -/
def request : Codec Request :=
  iso (sigma requestCs) Request.toSig Request.ofSig (fun x => by cases x <;> rfl)

/-- Error kinds carried by `Response.error`. -/
inductive ErrorKind where
  /-- The request frame did not decode (bad tag, truncated field, trailing bytes …). -/
  | malformed
  /-- The request frame's length is above `requestCap`. -/
  | tooLong
  /-- No document is open. -/
  | noDocument
  /-- The document did not open (`SafePdf.Api.Error`). -/
  | openFailed
  /-- A per-page or per-item call failed (page out of range, bad zoom or rotation, no such
  attachment, core error). -/
  | pageFailed
  /-- The response would exceed `responseCap` (or a field its codec's range). -/
  | responseTooLarge
  deriving DecidableEq, Repr, Inhabited

/-- The wire number of an error kind. -/
def ErrorKind.toNat : ErrorKind → Nat
  | .malformed => 1 | .tooLong => 2 | .noDocument => 3 | .openFailed => 4 | .pageFailed => 5
  | .responseTooLarge => 6

/-- The error kind of a wire number. -/
def ErrorKind.ofNat? : Nat → Option ErrorKind
  | 1 => some .malformed | 2 => some .tooLong | 3 => some .noDocument | 4 => some .openFailed
  | 5 => some .pageFailed | 6 => some .responseTooLarge | _ => none

/-- `ErrorKind`, as its wire number. -/
def errorKind : Codec ErrorKind :=
  partialIso nat ErrorKind.toNat ErrorKind.ofNat? (fun k => by cases k <;> rfl)

/-- **A response** from the worker. -/
inductive Response where
  /-- The open document: page count, opened by the repair path, encrypted. -/
  | docInfo (pages : Nat) (repaired encrypted : Bool)
  /-- A page's label and displayed size in points (CropBox, `/Rotate` applied) and its
  `/Rotate` in quarter turns. -/
  | pageInfo (label : String) (width height : Rat) (rotation : Nat)
  /-- A rendered page: `4 · width · height` RGBA bytes, rows from the top, and whether the page
  is **complete** (task 13.4d). `false`: the render work allowance (`Limits.renderStepFactor`,
  `renderStepFloor`) was spent, the bytes are the pixels painted until then (a partial page, still
  `4 · width · height` bytes) and the client shows them with the stopped-page message and does not
  render the page again. -/
  | image (width height : Nat) (rgba : ByteArray) (complete : Bool)
  /-- A page's text in reading order and its glyphs in content order. -/
  | text (text : String) (glyphs : List Glyph)
  /-- The outline in preorder. -/
  | outline (items : List OutlineItem)
  /-- A page's links. -/
  | links (links : List Link)
  /-- The request failed. -/
  | error (kind : ErrorKind) (message : String)
  /-- Answer to `quit`. -/
  | bye
  /-- Task 12.2d: a page's selection index — its cells in reading order, the direction of each
  line and, per cell, whether its glyph is not painted (`App.Select.PageIndex`). -/
  | pageIndex (cells : List Cell) (lineDirs : List Nat) (hidden : List Bool)
  /-- Task 12.2d: a page's links as the viewer reads them. -/
  | viewLinks (links : List ViewLink)
  /-- Task 13.13a: the document facts. -/
  | docFacts (facts : DocFacts)
  /-- Task 13.13a: an attachment's decoded bytes. -/
  | attachment (bytes : ByteArray)
  /-- Task 13.13b: a Save's **update** (the bytes after the original ones: the file is
  `bytes ++ update`) and the ids the plan wrote and deleted (`App.Save.Plan`; their count is
  the marks written or deleted; `strictCheck` takes them back). An empty update: nothing to
  write (the file stays as it is). -/
  | saveUpdate (update : ByteArray) (written gone : List Nat)
  /-- Task 13.13b: the strict check passed; the marks read back from the checked bytes. -/
  | checked (marks : List App.Marks.Mark)
  /-- Task 13.13b: the preview's update (the preview document is `bytes ++ update`); `none`:
  no saved mark is changed or deleted (`App.Save.preview`'s `none`). -/
  | preview (update : Option ByteArray)
  /-- Task 14.9: the verdict of each signature field of the open document, in harvest order
  (`WireVerdict.ofVerdict` of `Api.verifySignatures`; empty: no signature field). -/
  | sigVerdicts (verdicts : List WireVerdict)
  /-- Task 14.9: **no verdict** — the document does not open on the strict path, so
  `Api.verifySignatures` checks none of its signatures; `why` is its error. The shells show the
  document as "not verified" (`docs/signatures.md`), never as unsigned or invalid. -/
  | sigNotVerified (why : String)
  deriving DecidableEq, Inhabited

/-- The payload of each response tag (tag 0 and tags above 17 are invalid). -/
def ResponseP : Nat → Type
  | 1 => Nat × Bool × Bool
  | 2 => String × Rat × Rat × Nat
  | 3 => Nat × Nat × ByteArray × Bool
  | 4 => String × List Glyph
  | 5 => List OutlineItem
  | 6 => List Link
  | 7 => ErrorKind × String
  | 8 => Unit
  | 9 => List Cell × List Nat × List Bool
  | 10 => List ViewLink
  | 11 => DocFacts
  | 12 => ByteArray
  | 13 => ByteArray × List Nat × List Nat
  | 14 => List App.Marks.Mark
  | 15 => Option ByteArray
  | 16 => List WireVerdict
  | 17 => String
  | _ => Empty

/-- The payload codec of each response tag. -/
def responseCs : (t : Nat) → Codec (ResponseP t)
  | 0 => reject 0
  | 1 => pair nat (pair bool bool)
  | 2 => pair string (pair rat (pair rat nat))
  | 3 => pair nat (pair nat (pair bytes bool))
  | 4 => pair string (list glyph glyph_ne)
  | 5 => list outlineItem outlineItem_ne
  | 6 => list link link_ne
  | 7 => pair errorKind string
  | 8 => unit
  | 9 => pair (list cell cell_ne) (pair (list nat nat_ne) (list bool bool_ne))
  | 10 => list viewLink viewLink_ne
  | 11 => docFacts
  | 12 => bytes
  | 13 => pair bytes (pair ids ids)
  | 14 => list mark mark_ne
  | 15 => option bytes
  | 16 => list wireVerdict wireVerdict_ne
  | 17 => string
  | t + 18 => reject (t + 18)

/-- `Response` as a tagged payload. -/
def Response.toSig : Response → (t : Nat) × ResponseP t
  | .docInfo n r e => ⟨1, (n, r, e)⟩
  | .pageInfo l w h r => ⟨2, (l, w, h, r)⟩
  | .image w h d c => ⟨3, (w, h, d, c)⟩
  | .text s gs => ⟨4, (s, gs)⟩
  | .outline is => ⟨5, is⟩
  | .links ls => ⟨6, ls⟩
  | .error k m => ⟨7, (k, m)⟩
  | .bye => ⟨8, ()⟩
  | .pageIndex cs ds hs => ⟨9, (cs, ds, hs)⟩
  | .viewLinks ls => ⟨10, ls⟩
  | .docFacts f => ⟨11, f⟩
  | .attachment b => ⟨12, b⟩
  | .saveUpdate u w g => ⟨13, (u, w, g)⟩
  | .checked ms => ⟨14, ms⟩
  | .preview u => ⟨15, u⟩
  | .sigVerdicts vs => ⟨16, vs⟩
  | .sigNotVerified w => ⟨17, w⟩

/-- The inverse of `Response.toSig`. -/
def Response.ofSig : (t : Nat) × ResponseP t → Response
  | ⟨0, e⟩ => e.elim
  | ⟨1, (n, r, e)⟩ => .docInfo n r e
  | ⟨2, (l, w, h, r)⟩ => .pageInfo l w h r
  | ⟨3, (w, h, d, c)⟩ => .image w h d c
  | ⟨4, (s, gs)⟩ => .text s gs
  | ⟨5, is⟩ => .outline is
  | ⟨6, ls⟩ => .links ls
  | ⟨7, (k, m)⟩ => .error k m
  | ⟨8, _⟩ => .bye
  | ⟨9, (cs, ds, hs)⟩ => .pageIndex cs ds hs
  | ⟨10, ls⟩ => .viewLinks ls
  | ⟨11, f⟩ => .docFacts f
  | ⟨12, b⟩ => .attachment b
  | ⟨13, (u, w, g)⟩ => .saveUpdate u w g
  | ⟨14, ms⟩ => .checked ms
  | ⟨15, u⟩ => .preview u
  | ⟨16, vs⟩ => .sigVerdicts vs
  | ⟨17, w⟩ => .sigNotVerified w
  | ⟨_ + 18, e⟩ => e.elim

/-- **The response codec**: one tag byte, then the fields. -/
def response : Codec Response :=
  iso (sigma responseCs) Response.toSig Response.ofSig (fun x => by cases x <;> rfl)

/-! ## The protocol theorems, instantiated -/

/-- **Round trip (requests)**: a request whose numbers are in range (`request.valid`) decodes
from its encoding. -/
theorem request_roundtrip (m : Request) (hv : request.valid m = true) :
    decodeBody request (request.enc m) = .ok m :=
  decodeBody_rt request m hv

/-- **Round trip (responses)**. -/
theorem response_roundtrip (m : Response) (hv : response.valid m = true) :
    decodeBody response (response.enc m) = .ok m :=
  decodeBody_rt response m hv

/-- **Framed round trip (requests)**: a valid request within `requestCap` decodes from its
frame, and the next frame starts right after it. -/
theorem request_frame_roundtrip (l : Limits) (m : Request) (hv : request.valid m = true)
    (hs : (request.enc m).size ≤ requestCap l) :
    decodeFrame request (requestCap l) (encodeFrame request m) 0 =
      .ok m (encodeFrame request m).size :=
  decodeFrame_encodeFrame request hv hs (requestCap_lt l)

/-- **Framed round trip (responses)**. -/
theorem response_frame_roundtrip (l : Limits) (m : Response) (hv : response.valid m = true)
    (hs : (response.enc m).size ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response m) 0 =
      .ok m (encodeFrame response m).size :=
  decodeFrame_encodeFrame response hv hs (responseCap_lt l)

/-- **Round trip of a rendered page with its completeness flag** (task 13.4d): the flag, the size
and the pixels come back as sent, whether the page is complete or a partial one. -/
theorem image_roundtrip (w h : Nat) (d : ByteArray) (c : Bool)
    (hv : response.valid (.image w h d c) = true) :
    decodeBody response (response.enc (.image w h d c)) = .ok (.image w h d c) :=
  response_roundtrip _ hv

/-- **Framed round trip of a rendered page with its flag** (task 13.4d), within the response cap. -/
theorem image_frame_roundtrip (l : Limits) (w h : Nat) (d : ByteArray) (c : Bool)
    (hv : response.valid (.image w h d c) = true)
    (hs : (response.enc (.image w h d c)).size ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response (.image w h d c)) 0 =
      .ok (.image w h d c) (encodeFrame response (.image w h d c)).size :=
  response_frame_roundtrip l _ hv hs

/-- **Framing (requests)**: a stream of encoded requests decodes back to the list. -/
theorem request_stream (l : Limits) (ms : List Request)
    (hv : ∀ m ∈ ms, request.valid m = true ∧ (request.enc m).size ≤ requestCap l) :
    decodeStream request (requestCap l) (encodeFrames request ms) = .ok ms :=
  decodeStream_encodeFrames request (requestCap_lt l) ms hv

/-- **Framing (responses)**. -/
theorem response_stream (l : Limits) (ms : List Response)
    (hv : ∀ m ∈ ms, response.valid m = true ∧ (response.enc m).size ≤ responseCap l) :
    decodeStream response (responseCap l) (encodeFrames response ms) = .ok ms :=
  decodeStream_encodeFrames response (responseCap_lt l) ms hv

/-- **No early message (requests)**: a strict prefix of a request frame is `incomplete`, never
a decoded message. -/
theorem request_prefix (l : Limits) (m : Request) (hs : (request.enc m).size ≤ requestCap l)
    {k : Nat} (hk : k < (encodeFrame request m).size) :
    decodeFrame request (requestCap l) ((encodeFrame request m).extract 0 k) 0 = .incomplete :=
  decodeFrame_prefix request hs (requestCap_lt l) hk

/-- **No early message (responses)**. -/
theorem response_prefix (l : Limits) (m : Response) (hs : (response.enc m).size ≤ responseCap l)
    {k : Nat} (hk : k < (encodeFrame response m).size) :
    decodeFrame response (responseCap l) ((encodeFrame response m).extract 0 k) 0 = .incomplete :=
  decodeFrame_prefix response hs (responseCap_lt l) hk

/-- **Bounded**: a decoded frame is never longer than the cap plus the header. -/
theorem frame_bounded {α : Type} (c : Codec α) {cap : Nat} {bs : ByteArray} {p q : Nat} {m : α}
    (h : decodeFrame c cap bs p = .ok m q) : q - p ≤ 4 + cap := by
  have := (decodeFrame_next_le c h).1; omega

/-! ## Helpers for the shells -/

/-- The frame of a response the worker sends: `r` itself when it is valid and within
`responseCap l`, else a `responseTooLarge` error (which always fits). -/
def frameResponse (l : Limits) (r : Response) : ByteArray :=
  let body := response.enc r
  if response.valid r && decide (body.size ≤ responseCap l) then header body.size ++ body
  else encodeFrame response (.error .responseTooLarge
    s!"response of {body.size} bytes exceeds the cap of {responseCap l} bytes")

/-- The frame of a request; `none` when it is not valid or above `requestCap l`. -/
def frameRequest (l : Limits) (r : Request) : Option ByteArray :=
  let body := request.enc r
  if request.valid r && decide (body.size ≤ requestCap l) then some (header body.size ++ body)
  else none

/-! ### Task 13.13a: document facts and attachments -/

/-- A LEB128 number below `2^(7(k+1))` takes at most `k + 1` bytes. -/
theorem encNat_size_le : ∀ (k n : Nat), n < 2 ^ (7 * (k + 1)) → (encNat n).size ≤ k + 1
  | k, n, hn => by
    rw [encNat]
    split
    · simp
    · rename_i h128
      match k with
      | 0 => simp at hn; omega
      | k + 1 =>
        have hn' : n / 128 < 2 ^ (7 * (k + 1)) := by
          have : 2 ^ (7 * (k + 1 + 1)) = 2 ^ (7 * (k + 1)) * 128 := by
            rw [show 7 * (k + 1 + 1) = 7 * (k + 1) + 7 by omega, Nat.pow_add]
          rw [this] at hn
          exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn
        have := encNat_size_le k (n / 128) hn'
        simp only [ByteArray.size_append, size_single]
        omega

/-- A valid number takes at most `maxNatBytes` = 20 bytes. -/
theorem nat_size_le (n : Nat) (hv : nat.valid n = true) : (nat.enc n).size ≤ 20 := by
  simp only [nat] at hv ⊢
  exact encNat_size_le 19 n (of_decide_eq_true hv)

/-- **Size cap of the `/Annots` count** (task 13.59): a valid page's count adds at most 20 bytes
to its facts (`maxNatBytes`), so the 30,000-page tree's answer grows by at most 600,000 bytes,
far below `responseCap`. -/
theorem pageFacts_annots_size_le (p : PageFacts) (hv : pageFacts.valid p = true) :
    (pageFacts.enc p).size ≤
      (box.enc p.crop).size + (nat.enc p.rotation).size + (string.enc p.label).size + 20 := by
  have hn : nat.valid p.annots = true := by
    rw [pageFacts_valid] at hv
    simp only [Bool.and_eq_true] at hv
    exact hv.2
  have := nat_size_le _ hn
  rw [pageFacts_size]
  omega

/-- Every request cap leaves room for 64 bytes. -/
theorem requestCap_ge (l : Limits) : 64 ≤ requestCap l := by
  unfold requestCap frameMax; omega

/-- The `docFacts` request is valid and one byte long. -/
theorem docFacts_request_valid : request.valid .docFacts = true ∧ (request.enc .docFacts).size = 1 :=
  ⟨rfl, rfl⟩

/-- An `attachment i` request (`i < 2^140`) is valid and at most 21 bytes long. -/
theorem attachment_request_valid (i : Nat) (hi : i < 2 ^ 140) :
    request.valid (.attachment i) = true ∧ (request.enc (.attachment i)).size ≤ 21 := by
  have hv : nat.valid i = true := by simp [nat, maxNatBytes, hi]
  have hs := nat_size_le i hv
  refine ⟨?_, ?_⟩
  · simp only [request, iso, partialIso, sigma, Request.toSig, requestCs, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨by decide, hv⟩
  · simp only [request, iso, partialIso, sigma, Request.toSig, requestCs, ByteArray.size_append,
      size_single]
    omega

/-- **Round trip of the `docFacts` request** (task 13.13a). -/
theorem docFacts_request_roundtrip :
    decodeBody request (request.enc .docFacts) = .ok .docFacts :=
  request_roundtrip _ docFacts_request_valid.1

/-- **Round trip of an `attachment` request** (task 13.13a). -/
theorem attachment_request_roundtrip (i : Nat) (hi : i < 2 ^ 140) :
    decodeBody request (request.enc (.attachment i)) = .ok (.attachment i) :=
  request_roundtrip _ (attachment_request_valid i hi).1

/-- **Framed round trip of the facts requests** (task 13.13a): both always fit `requestCap`. -/
theorem facts_request_frame_roundtrip (l : Limits) (i : Nat) (hi : i < 2 ^ 140) :
    decodeFrame request (requestCap l) (encodeFrame request .docFacts) 0 =
      .ok .docFacts (encodeFrame request .docFacts).size ∧
    decodeFrame request (requestCap l) (encodeFrame request (.attachment i)) 0 =
      .ok (.attachment i) (encodeFrame request (.attachment i)).size := by
  have h64 := requestCap_ge l
  have ha := attachment_request_valid i hi
  exact ⟨request_frame_roundtrip l _ docFacts_request_valid.1
      (by rw [docFacts_request_valid.2]; omega),
    request_frame_roundtrip l _ ha.1 (by omega)⟩

/-- **Framing of the facts requests** (task 13.13a): a stream of them decodes back to the list. -/
theorem facts_request_stream (l : Limits) (i : Nat) (hi : i < 2 ^ 140) :
    decodeStream request (requestCap l) (encodeFrames request [.docFacts, .attachment i]) =
      .ok [.docFacts, .attachment i] := by
  have h64 := requestCap_ge l
  have ha := attachment_request_valid i hi
  apply request_stream
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨docFacts_request_valid.1, by rw [docFacts_request_valid.2]; omega⟩
  · exact ⟨ha.1, by omega⟩

/-- **Round trip of the document facts** (task 13.13a): a valid answer (numbers below `2^140`)
decodes to exactly the facts sent, every field. -/
theorem docFacts_roundtrip (f : DocFacts) (hv : response.valid (.docFacts f) = true) :
    decodeBody response (response.enc (.docFacts f)) = .ok (.docFacts f) :=
  response_roundtrip _ hv

/-- **Framed round trip of the document facts** (task 13.13a), within the response cap. -/
theorem docFacts_frame_roundtrip (l : Limits) (f : DocFacts)
    (hv : response.valid (.docFacts f) = true)
    (hs : (response.enc (.docFacts f)).size ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response (.docFacts f)) 0 =
      .ok (.docFacts f) (encodeFrame response (.docFacts f)).size :=
  response_frame_roundtrip l _ hv hs

/-- **No early facts** (task 13.13a): a strict prefix of a `docFacts` frame is incomplete. -/
theorem docFacts_prefix (l : Limits) (f : DocFacts)
    (hs : (response.enc (.docFacts f)).size ≤ responseCap l) {k : Nat}
    (hk : k < (encodeFrame response (.docFacts f)).size) :
    decodeFrame response (responseCap l) ((encodeFrame response (.docFacts f)).extract 0 k) 0 =
      .incomplete :=
  response_prefix l _ hs hk

/-- **The answer and nothing else** (task 13.13a): what `frameResponse` sends for a valid
response within the cap is its frame (facts above the cap become a `responseTooLarge` error,
never a truncated answer). -/
theorem frameResponse_fits (l : Limits) (r : Response) (hv : response.valid r = true)
    (hs : (response.enc r).size ≤ responseCap l) :
    frameResponse l r = encodeFrame response r := by
  simp [frameResponse, hv, hs, encodeFrame]

/-- The size of an `attachment` answer: the tag, the length, the bytes. -/
theorem attachment_size (b : ByteArray) :
    (response.enc (.attachment b)).size = 1 + (encNat b.size).size + b.size := by
  simp only [response, iso, partialIso, sigma, Response.toSig, responseCs, bytes,
    ByteArray.size_append, size_single]
  omega

/-- **Attachments fit** (task 13.13a): bytes within the attachments cap
(`Limits.maxDecodedStreamBytes`, which `Attachments.decode` never exceeds:
`Attachments.decode_size_le`) make a valid answer within `responseCap`, whenever the cap leaves
21 bytes beyond the attachments cap (`default_attachments_fit`). -/
theorem attachment_fits (l : Limits) (b : ByteArray) (hb : b.size ≤ l.maxDecodedStreamBytes)
    (hl : l.maxDecodedStreamBytes + 21 ≤ responseCap l) :
    response.valid (.attachment b) = true ∧ (response.enc (.attachment b)).size ≤ responseCap l := by
  have h32 := responseCap_lt l
  have hv : nat.valid b.size = true := by
    have h1 : b.size < 2 ^ 32 := by omega
    show decide (b.size < 2 ^ (7 * maxNatBytes)) = true
    exact decide_eq_true (Nat.lt_of_lt_of_le h1
      (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 7 * maxNatBytes)))
  have hs := nat_size_le _ hv
  simp only [nat] at hs
  refine ⟨?_, ?_⟩
  · simp only [response, iso, partialIso, sigma, Response.toSig, responseCs, bytes,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, hv⟩
  · rw [attachment_size]; omega

/-- The default limits leave room for the largest attachment in a response. -/
theorem default_attachments_fit :
    Limits.default.maxDecodedStreamBytes + 21 ≤ responseCap Limits.default := by
  decide

/-- **Round trip of an attachment's bytes** (task 13.13a). -/
theorem attachment_roundtrip (b : ByteArray) (hv : response.valid (.attachment b) = true) :
    decodeBody response (response.enc (.attachment b)) = .ok (.attachment b) :=
  response_roundtrip _ hv

/-- **Framed round trip of an attachment within the attachments cap** (task 13.13a): no
premise on the encoding beyond `attachment_fits`'s. -/
theorem attachment_frame_roundtrip (l : Limits) (b : ByteArray)
    (hb : b.size ≤ l.maxDecodedStreamBytes) (hl : l.maxDecodedStreamBytes + 21 ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response (.attachment b)) 0 =
      .ok (.attachment b) (encodeFrame response (.attachment b)).size :=
  have h := attachment_fits l b hb hl
  response_frame_roundtrip l _ h.1 h.2

/-- **No early attachment** (task 13.13a): a strict prefix of an attachment frame within the
attachments cap is incomplete. -/
theorem attachment_prefix (l : Limits) (b : ByteArray) (hb : b.size ≤ l.maxDecodedStreamBytes)
    (hl : l.maxDecodedStreamBytes + 21 ≤ responseCap l) {k : Nat}
    (hk : k < (encodeFrame response (.attachment b)).size) :
    decodeFrame response (responseCap l) ((encodeFrame response (.attachment b)).extract 0 k) 0 =
      .incomplete :=
  response_prefix l _ (attachment_fits l b hb hl).2 hk

/-- **Framing (responses)**: a stream of the facts answer and attachments decodes back to the
list (task 13.13a; an instance of `response_stream`). -/
theorem facts_stream (l : Limits) (f : DocFacts) (bs : List ByteArray)
    (hv : response.valid (.docFacts f) = true)
    (hs : (response.enc (.docFacts f)).size ≤ responseCap l)
    (hb : ∀ b ∈ bs, b.size ≤ l.maxDecodedStreamBytes)
    (hl : l.maxDecodedStreamBytes + 21 ≤ responseCap l) :
    decodeStream response (responseCap l)
      (encodeFrames response (.docFacts f :: bs.map .attachment)) =
      .ok (.docFacts f :: bs.map .attachment) := by
  apply response_stream
  intro m hm
  simp only [List.mem_cons, List.mem_map] at hm
  rcases hm with rfl | ⟨b, hbm, rfl⟩
  · exact ⟨hv, hs⟩
  · exact attachment_fits l b (hb b hbm) hl

/-! ### Task 13.13b: save, strict check and preview -/

/-- **Round trip of a `saveBuild` request** (task 13.13b): the store, the date and the IV seed
come back as sent. -/
theorem saveBuild_request_roundtrip (s : App.Marks.Store) (d : String) (v : ByteArray)
    (hv : request.valid (.saveBuild s d v) = true) :
    decodeBody request (request.enc (.saveBuild s d v)) = .ok (.saveBuild s d v) :=
  request_roundtrip _ hv

/-- **Round trip of a `strictCheck` request** (task 13.13b). -/
theorem strictCheck_request_roundtrip (b : ByteArray) (s : App.Marks.Store) (w g : List Nat)
    (hv : request.valid (.strictCheck b s w g) = true) :
    decodeBody request (request.enc (.strictCheck b s w g)) = .ok (.strictCheck b s w g) :=
  request_roundtrip _ hv

/-- **Round trip of a `preview` request** (task 13.13b). -/
theorem preview_request_roundtrip (s : App.Marks.Store) (d : String)
    (hv : request.valid (.preview s d) = true) :
    decodeBody request (request.enc (.preview s d)) = .ok (.preview s d) :=
  request_roundtrip _ hv

/-- **Framed round trip of a `saveBuild` request** (task 13.13b), within `requestCap`. -/
theorem saveBuild_request_frame_roundtrip (l : Limits) (s : App.Marks.Store) (d : String)
    (v : ByteArray) (hv : request.valid (.saveBuild s d v) = true)
    (hs : (request.enc (.saveBuild s d v)).size ≤ requestCap l) :
    decodeFrame request (requestCap l) (encodeFrame request (.saveBuild s d v)) 0 =
      .ok (.saveBuild s d v) (encodeFrame request (.saveBuild s d v)).size :=
  request_frame_roundtrip l _ hv hs

/-- **Framed round trip of a `strictCheck` request** (task 13.13b), within `requestCap`. -/
theorem strictCheck_request_frame_roundtrip (l : Limits) (b : ByteArray) (s : App.Marks.Store)
    (w g : List Nat) (hv : request.valid (.strictCheck b s w g) = true)
    (hs : (request.enc (.strictCheck b s w g)).size ≤ requestCap l) :
    decodeFrame request (requestCap l) (encodeFrame request (.strictCheck b s w g)) 0 =
      .ok (.strictCheck b s w g) (encodeFrame request (.strictCheck b s w g)).size :=
  request_frame_roundtrip l _ hv hs

/-- **Framed round trip of a `preview` request** (task 13.13b), within `requestCap`. -/
theorem preview_request_frame_roundtrip (l : Limits) (s : App.Marks.Store) (d : String)
    (hv : request.valid (.preview s d) = true)
    (hs : (request.enc (.preview s d)).size ≤ requestCap l) :
    decodeFrame request (requestCap l) (encodeFrame request (.preview s d)) 0 =
      .ok (.preview s d) (encodeFrame request (.preview s d)).size :=
  request_frame_roundtrip l _ hv hs

/-- **No early strict check** (task 13.13b): a strict prefix of a `strictCheck` frame (the
largest request beside `openDoc`: it carries a whole file) is incomplete. -/
theorem strictCheck_request_prefix (l : Limits) (b : ByteArray) (s : App.Marks.Store)
    (w g : List Nat) (hs : (request.enc (.strictCheck b s w g)).size ≤ requestCap l) {k : Nat}
    (hk : k < (encodeFrame request (.strictCheck b s w g)).size) :
    decodeFrame request (requestCap l) ((encodeFrame request (.strictCheck b s w g)).extract 0 k)
      0 = .incomplete :=
  request_prefix l _ hs hk

/-- **Framing of the save requests** (task 13.13b): `saveBuild`, `strictCheck` and `preview`
one after the other decode back to the list. -/
theorem save_request_stream (l : Limits) (s : App.Marks.Store) (d : String) (v b : ByteArray)
    (w g : List Nat)
    (hv : ∀ m ∈ [Request.saveBuild s d v, .strictCheck b s w g, .preview s d],
      request.valid m = true ∧ (request.enc m).size ≤ requestCap l) :
    decodeStream request (requestCap l)
      (encodeFrames request [.saveBuild s d v, .strictCheck b s w g, .preview s d]) =
      .ok [.saveBuild s d v, .strictCheck b s w g, .preview s d] :=
  request_stream l _ hv

/-- **A request within the cap is sent as it is** (task 13.13b): `frameRequest` of a valid
request within `requestCap` is its frame (else `none`: the client sends nothing). -/
theorem frameRequest_fits (l : Limits) (r : Request) (hv : request.valid r = true)
    (hs : (request.enc r).size ≤ requestCap l) :
    frameRequest l r = some (encodeFrame request r) := by
  simp [frameRequest, hv, hs, encodeFrame]

/-- **Round trip of a Save's update** (task 13.13b): the update bytes and the written and
deleted ids come back as sent. -/
theorem saveUpdate_roundtrip (u : ByteArray) (w g : List Nat)
    (hv : response.valid (.saveUpdate u w g) = true) :
    decodeBody response (response.enc (.saveUpdate u w g)) = .ok (.saveUpdate u w g) :=
  response_roundtrip _ hv

/-- **Framed round trip of a Save's update** (task 13.13b), within the response cap. -/
theorem saveUpdate_frame_roundtrip (l : Limits) (u : ByteArray) (w g : List Nat)
    (hv : response.valid (.saveUpdate u w g) = true)
    (hs : (response.enc (.saveUpdate u w g)).size ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response (.saveUpdate u w g)) 0 =
      .ok (.saveUpdate u w g) (encodeFrame response (.saveUpdate u w g)).size :=
  response_frame_roundtrip l _ hv hs

/-- **No early update** (task 13.13b): a strict prefix of a `saveUpdate` frame is incomplete,
so the GUI never appends a cut update. -/
theorem saveUpdate_prefix (l : Limits) (u : ByteArray) (w g : List Nat)
    (hs : (response.enc (.saveUpdate u w g)).size ≤ responseCap l) {k : Nat}
    (hk : k < (encodeFrame response (.saveUpdate u w g)).size) :
    decodeFrame response (responseCap l) ((encodeFrame response (.saveUpdate u w g)).extract 0 k)
      0 = .incomplete :=
  response_prefix l _ hs hk

/-- **Round trip of a strict check's marks** (task 13.13b). -/
theorem checked_roundtrip (ms : List App.Marks.Mark) (hv : response.valid (.checked ms) = true) :
    decodeBody response (response.enc (.checked ms)) = .ok (.checked ms) :=
  response_roundtrip _ hv

/-- **Framed round trip of a strict check's marks** (task 13.13b), within the response cap. -/
theorem checked_frame_roundtrip (l : Limits) (ms : List App.Marks.Mark)
    (hv : response.valid (.checked ms) = true)
    (hs : (response.enc (.checked ms)).size ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response (.checked ms)) 0 =
      .ok (.checked ms) (encodeFrame response (.checked ms)).size :=
  response_frame_roundtrip l _ hv hs

/-- **No early check result** (task 13.13b): a strict prefix of a `checked` frame is
incomplete. -/
theorem checked_prefix (l : Limits) (ms : List App.Marks.Mark)
    (hs : (response.enc (.checked ms)).size ≤ responseCap l) {k : Nat}
    (hk : k < (encodeFrame response (.checked ms)).size) :
    decodeFrame response (responseCap l) ((encodeFrame response (.checked ms)).extract 0 k) 0 =
      .incomplete :=
  response_prefix l _ hs hk

/-- **Round trip of a preview's update** (task 13.13b), present or not. -/
theorem preview_roundtrip (u : Option ByteArray) (hv : response.valid (.preview u) = true) :
    decodeBody response (response.enc (.preview u)) = .ok (.preview u) :=
  response_roundtrip _ hv

/-- **Framed round trip of a preview's update** (task 13.13b), within the response cap. -/
theorem preview_frame_roundtrip (l : Limits) (u : Option ByteArray)
    (hv : response.valid (.preview u) = true)
    (hs : (response.enc (.preview u)).size ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response (.preview u)) 0 =
      .ok (.preview u) (encodeFrame response (.preview u)).size :=
  response_frame_roundtrip l _ hv hs

/-- **No early preview** (task 13.13b): a strict prefix of a `preview` frame is incomplete. -/
theorem preview_prefix (l : Limits) (u : Option ByteArray)
    (hs : (response.enc (.preview u)).size ≤ responseCap l) {k : Nat}
    (hk : k < (encodeFrame response (.preview u)).size) :
    decodeFrame response (responseCap l) ((encodeFrame response (.preview u)).extract 0 k) 0 =
      .incomplete :=
  response_prefix l _ hs hk

/-- **Framing of the save answers** (task 13.13b): an update, a check result and a preview one
after the other decode back to the list. -/
theorem save_stream (l : Limits) (u : ByteArray) (w g : List Nat) (ms : List App.Marks.Mark)
    (p : Option ByteArray)
    (hv : ∀ m ∈ [Response.saveUpdate u w g, .checked ms, .preview p],
      response.valid m = true ∧ (response.enc m).size ≤ responseCap l) :
    decodeStream response (responseCap l)
      (encodeFrames response [.saveUpdate u w g, .checked ms, .preview p]) =
      .ok [.saveUpdate u w g, .checked ms, .preview p] :=
  response_stream l _ hv

/-- The items of a list of valid numbers take at most 20 bytes each. -/
theorem encItems_nat_size_le : ∀ xs : List Nat, xs.all nat.valid = true →
    (encItems nat xs).size ≤ 20 * xs.length
  | [], _ => by simp [encItems]
  | x :: xs, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    have h1 := nat_size_le x hv.1
    have h2 := encItems_nat_size_le xs hv.2
    simp only [encItems, ByteArray.size_append, List.length_cons]
    omega

/-- A valid list of ids takes at most 20 bytes per id plus 20 for the count. -/
theorem ids_size_le (xs : List Nat) (hv : ids.valid xs = true) :
    (ids.enc xs).size ≤ 20 * (xs.length + 1) := by
  simp only [ids, list, Bool.and_eq_true] at hv ⊢
  rw [foldl_encItems, ByteArray.size_append]
  have h1 := nat_size_le _ hv.1
  have h2 := encItems_nat_size_le xs hv.2
  simp only [nat] at h1
  omega

/-- A byte string within the response cap has a valid length. -/
theorem bytes_valid_of_le (l : Limits) (b : ByteArray) (hb : b.size ≤ responseCap l) :
    nat.valid b.size = true := by
  have h32 := responseCap_lt l
  have h1 : b.size < 2 ^ 32 := by omega
  show decide (b.size < 2 ^ (7 * maxNatBytes)) = true
  exact decide_eq_true (Nat.lt_of_lt_of_le h1
    (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 7 * maxNatBytes)))

/-- **Updates fit** (task 13.13b): an update within the input cap (`Limits.maxInputBytes`; the
whole file `bytes ++ update` reopens strictly in `Save.build`) and valid id lists make a valid
answer within `responseCap`, whenever the cap leaves 21 bytes plus 20 per id (and per list)
beyond the input cap (`default_saveUpdate_room`: room for 50,000 ids). -/
theorem saveUpdate_fits (l : Limits) (u : ByteArray) (w g : List Nat)
    (hu : u.size ≤ l.maxInputBytes) (hw : ids.valid w = true) (hg : ids.valid g = true)
    (hl : l.maxInputBytes + 21 + 20 * (w.length + g.length + 2) ≤ responseCap l) :
    response.valid (.saveUpdate u w g) = true ∧
      (response.enc (.saveUpdate u w g)).size ≤ responseCap l := by
  have hv := bytes_valid_of_le l u (by omega)
  have hs := nat_size_le _ hv
  simp only [nat] at hs
  have hws := ids_size_le w hw
  have hgs := ids_size_le g hg
  refine ⟨?_, ?_⟩
  · simp only [response, iso, partialIso, sigma, Response.toSig, responseCs, pair, bytes,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, hv, hw, hg⟩
  · simp only [response, iso, partialIso, sigma, Response.toSig, responseCs, pair, bytes,
      ByteArray.size_append, size_single]
    rw [Nat.mul_add] at hws hgs
    omega

/-- The default limits leave room for an update of the largest file with 50,000 ids. -/
theorem default_saveUpdate_room :
    Limits.default.maxInputBytes + 21 + 20 * (50000 + 2) ≤ responseCap Limits.default := by
  decide

/-- **Previews fit** (task 13.13b): no update, or one within the input cap, makes a valid answer
within `responseCap` whenever the cap leaves 22 bytes beyond the input cap (true of the
defaults, `default_saveUpdate_room`). -/
theorem preview_fits (l : Limits) (u : Option ByteArray)
    (hu : ∀ b ∈ u, b.size ≤ l.maxInputBytes) (hl : l.maxInputBytes + 22 ≤ responseCap l) :
    response.valid (.preview u) = true ∧ (response.enc (.preview u)).size ≤ responseCap l := by
  cases u with
  | none =>
    refine ⟨rfl, ?_⟩
    have : (response.enc (.preview none)).size = 2 := rfl
    omega
  | some b =>
    have hb := hu b rfl
    have hv := bytes_valid_of_le l b (by omega)
    have hs := nat_size_le _ hv
    simp only [nat] at hs
    refine ⟨?_, ?_⟩
    · simp only [response, iso, partialIso, sigma, Response.toSig, responseCs, option,
        optionCs, bytes, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, by decide, hv⟩
    · simp only [response, iso, partialIso, sigma, Response.toSig, responseCs, option,
        optionCs, bytes, ByteArray.size_append, size_single]
      omega

/-! ### Task 14.9: signature verification -/

/-- A number below `2^32` (anything within a frame) is valid. -/
theorem nat_valid_of_lt32 (n : Nat) (h : n < 2 ^ 32) : nat.valid n = true := by
  show decide (n < 2 ^ (7 * maxNatBytes)) = true
  exact decide_eq_true (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 7 * maxNatBytes)))

/-- Each anchor is at most the anchors' total size. -/
theorem size_le_anchorBytes : ∀ {as : List ByteArray} {b : ByteArray}, b ∈ as →
    b.size ≤ anchorBytes as
  | x :: xs, b, h => by
    simp only [anchorBytes, List.map_cons, List.sum_cons] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := size_le_anchorBytes (as := xs) h
      simp only [anchorBytes] at this
      omega

/-- The items of valid byte strings take at most 20 bytes each beyond their bytes. -/
theorem encItems_bytes_size_le : ∀ as : List ByteArray, as.all bytes.valid = true →
    (encItems bytes as).size ≤ 20 * as.length + anchorBytes as
  | [], _ => by simp [encItems, anchorBytes]
  | b :: bs, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    have h1 : (nat.enc b.size).size ≤ 20 := nat_size_le b.size hv.1
    have h2 := encItems_bytes_size_le bs hv.2
    simp only [nat] at h1
    simp only [encItems, bytes, ByteArray.size_append, List.length_cons, anchorBytes,
      List.map_cons, List.sum_cons] at h2 ⊢
    omega

/-- **`verifySigs` requests fit** (task 14.9): anchors within the limits (`anchorsOk`) and a
time within the codec's range make a valid request within `requestCap`, whenever the cap leaves
41 bytes plus 20 per anchor beyond the anchors' bytes (`default_verifySigs_room`). -/
theorem verifySigs_request_fits (l : Limits) (as : List ByteArray) (t : Int)
    (ha : anchorsOk l as = true) (ht : int.valid t = true)
    (hl : l.maxSigAnchorBytes + 20 * l.maxSigAnchors + 41 ≤ requestCap l) :
    request.valid (.verifySigs as t) = true ∧
      (request.enc (.verifySigs as t)).size ≤ requestCap l := by
  have h32 := requestCap_lt l
  simp only [anchorsOk, Bool.and_eq_true, decide_eq_true_eq] at ha
  have hall : as.all bytes.valid = true := by
    rw [List.all_eq_true]
    intro b hb
    have := size_le_anchorBytes hb
    exact nat_valid_of_lt32 _ (by omega)
  have hlen : nat.valid as.length = true := nat_valid_of_lt32 _ (by omega)
  have hi := encItems_bytes_size_le as hall
  have hn := nat_size_le _ hlen
  simp only [nat] at hn
  have hts : (int.enc t).size ≤ 20 := nat_size_le (zigzag t) ht
  refine ⟨?_, ?_⟩
  · simp only [request, iso, partialIso, sigma, Request.toSig, requestCs, pair, list,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, ⟨hlen, hall⟩, ht⟩
  · simp only [request, iso, partialIso, sigma, Request.toSig, requestCs, pair, list,
      ByteArray.size_append, size_single]
    rw [foldl_encItems, ByteArray.size_append]
    have : 20 * as.length ≤ 20 * l.maxSigAnchors := Nat.mul_le_mul_left 20 ha.1
    omega

/-- The default limits leave room for the most anchors of the most bytes in one request. -/
theorem default_verifySigs_room :
    Limits.default.maxSigAnchorBytes + 20 * Limits.default.maxSigAnchors + 41 ≤
      requestCap Limits.default := by
  decide

/-- **Round trip of a `verifySigs` request** (task 14.9): the anchors and the time come back as
sent. -/
theorem verifySigs_request_roundtrip (as : List ByteArray) (t : Int)
    (hv : request.valid (.verifySigs as t) = true) :
    decodeBody request (request.enc (.verifySigs as t)) = .ok (.verifySigs as t) :=
  request_roundtrip _ hv

/-- **Framed round trip of a `verifySigs` request** (task 14.9): anchors within the limits need
no premise on the encoding beyond `verifySigs_request_fits`'s. -/
theorem verifySigs_request_frame_roundtrip (l : Limits) (as : List ByteArray) (t : Int)
    (ha : anchorsOk l as = true) (ht : int.valid t = true)
    (hl : l.maxSigAnchorBytes + 20 * l.maxSigAnchors + 41 ≤ requestCap l) :
    decodeFrame request (requestCap l) (encodeFrame request (.verifySigs as t)) 0 =
      .ok (.verifySigs as t) (encodeFrame request (.verifySigs as t)).size :=
  have h := verifySigs_request_fits l as t ha ht hl
  request_frame_roundtrip l _ h.1 h.2

/-- **No early `verifySigs`** (task 14.9): a strict prefix of its frame is incomplete. -/
theorem verifySigs_request_prefix (l : Limits) (as : List ByteArray) (t : Int)
    (ha : anchorsOk l as = true) (ht : int.valid t = true)
    (hl : l.maxSigAnchorBytes + 20 * l.maxSigAnchors + 41 ≤ requestCap l) {k : Nat}
    (hk : k < (encodeFrame request (.verifySigs as t)).size) :
    decodeFrame request (requestCap l) ((encodeFrame request (.verifySigs as t)).extract 0 k) 0 =
      .incomplete :=
  request_prefix l _ (verifySigs_request_fits l as t ha ht hl).2 hk

/-- **Framing of the signature requests** (task 14.9): `verifySigs` between other requests
decodes back to the list. -/
theorem sig_request_stream (l : Limits) (as : List ByteArray) (t : Int)
    (ha : anchorsOk l as = true) (ht : int.valid t = true)
    (hl : l.maxSigAnchorBytes + 20 * l.maxSigAnchors + 41 ≤ requestCap l) :
    decodeStream request (requestCap l)
      (encodeFrames request [.docFacts, .verifySigs as t, .info]) =
      .ok [.docFacts, .verifySigs as t, .info] := by
  have h64 := requestCap_ge l
  have hf := verifySigs_request_fits l as t ha ht hl
  apply request_stream
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨docFacts_request_valid.1, by rw [docFacts_request_valid.2]; omega⟩
  · exact hf
  · exact ⟨rfl, by have : (request.enc .info).size = 1 := rfl; omega⟩

/-- **Round trip of the verdicts** (task 14.9): a valid answer decodes to exactly the verdicts
sent, every field of every verdict. -/
theorem sigVerdicts_roundtrip (vs : List WireVerdict)
    (hv : response.valid (.sigVerdicts vs) = true) :
    decodeBody response (response.enc (.sigVerdicts vs)) = .ok (.sigVerdicts vs) :=
  response_roundtrip _ hv

/-- **Framed round trip of the verdicts** (task 14.9), within the response cap (an answer above
it is sent as a `responseTooLarge` error, `frameResponse`). -/
theorem sigVerdicts_frame_roundtrip (l : Limits) (vs : List WireVerdict)
    (hv : response.valid (.sigVerdicts vs) = true)
    (hs : (response.enc (.sigVerdicts vs)).size ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response (.sigVerdicts vs)) 0 =
      .ok (.sigVerdicts vs) (encodeFrame response (.sigVerdicts vs)).size :=
  response_frame_roundtrip l _ hv hs

/-- **No early verdicts** (task 14.9): a strict prefix of a `sigVerdicts` frame is incomplete,
so the GUI never shows a cut verdict list. -/
theorem sigVerdicts_prefix (l : Limits) (vs : List WireVerdict)
    (hs : (response.enc (.sigVerdicts vs)).size ≤ responseCap l) {k : Nat}
    (hk : k < (encodeFrame response (.sigVerdicts vs)).size) :
    decodeFrame response (responseCap l) ((encodeFrame response (.sigVerdicts vs)).extract 0 k)
      0 = .incomplete :=
  response_prefix l _ hs hk

/-- The size of a `sigNotVerified` answer: the tag, the length, the text's bytes. -/
theorem sigNotVerified_size (w : String) :
    (response.enc (.sigNotVerified w)).size = 1 + (encNat w.toUTF8.size).size + w.toUTF8.size := by
  simp only [response, iso, partialIso, sigma, Response.toSig, responseCs, string, bytes,
    ByteArray.size_append, size_single]
  omega

/-- **"Not verified" fits** (task 14.9): the answer of a file without a verdict, with a reason
of at most the cap less 21 bytes, is valid and within `responseCap`. -/
theorem sigNotVerified_fits (l : Limits) (w : String) (hw : w.toUTF8.size + 21 ≤ responseCap l) :
    response.valid (.sigNotVerified w) = true ∧
      (response.enc (.sigNotVerified w)).size ≤ responseCap l := by
  have h32 := responseCap_lt l
  have hv : nat.valid w.toUTF8.size = true := nat_valid_of_lt32 _ (by omega)
  have hs := nat_size_le _ hv
  simp only [nat] at hs
  refine ⟨?_, ?_⟩
  · simp only [response, iso, partialIso, sigma, Response.toSig, responseCs, string, bytes,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, hv⟩
  · rw [sigNotVerified_size]; omega

/-- **Round trip of "not verified"** (task 14.9): the answer comes back as sent, a message of
its own — never an empty verdict list (`sigNotVerified_ne`). -/
theorem sigNotVerified_roundtrip (w : String) (hv : response.valid (.sigNotVerified w) = true) :
    decodeBody response (response.enc (.sigNotVerified w)) = .ok (.sigNotVerified w) :=
  response_roundtrip _ hv

/-- **"Not verified" is not a verdict list** (task 14.9): a valid `sigNotVerified` answer never
decodes as `sigVerdicts` (empty or not), so the shells cannot show such a file as unsigned. -/
theorem sigNotVerified_ne (w : String) (vs : List WireVerdict)
    (hv : response.valid (.sigNotVerified w) = true) :
    decodeBody response (response.enc (.sigNotVerified w)) ≠ .ok (.sigVerdicts vs) := by
  rw [sigNotVerified_roundtrip w hv]
  intro h
  cases h

/-- **Framed round trip of "not verified"** (task 14.9), for a reason within `sigNotVerified_fits`. -/
theorem sigNotVerified_frame_roundtrip (l : Limits) (w : String)
    (hw : w.toUTF8.size + 21 ≤ responseCap l) :
    decodeFrame response (responseCap l) (encodeFrame response (.sigNotVerified w)) 0 =
      .ok (.sigNotVerified w) (encodeFrame response (.sigNotVerified w)).size :=
  have h := sigNotVerified_fits l w hw
  response_frame_roundtrip l _ h.1 h.2

/-- **No early "not verified"** (task 14.9): a strict prefix of its frame is incomplete. -/
theorem sigNotVerified_prefix (l : Limits) (w : String) (hw : w.toUTF8.size + 21 ≤ responseCap l)
    {k : Nat} (hk : k < (encodeFrame response (.sigNotVerified w)).size) :
    decodeFrame response (responseCap l) ((encodeFrame response (.sigNotVerified w)).extract 0 k)
      0 = .incomplete :=
  response_prefix l _ (sigNotVerified_fits l w hw).2 hk

/-- **Framing of the signature answers** (task 14.9): verdicts and a "not verified" one after
the other decode back to the list. -/
theorem sig_stream (l : Limits) (vs : List WireVerdict) (w : String)
    (hv : response.valid (.sigVerdicts vs) = true)
    (hs : (response.enc (.sigVerdicts vs)).size ≤ responseCap l)
    (hw : w.toUTF8.size + 21 ≤ responseCap l) :
    decodeStream response (responseCap l)
      (encodeFrames response [.sigVerdicts vs, .sigNotVerified w]) =
      .ok [.sigVerdicts vs, .sigNotVerified w] := by
  apply response_stream
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨hv, hs⟩
  · exact sigNotVerified_fits l w hw

/-! ## Checks -/

/-- The error of a decode result, if any. -/
private def errOf {α : Type} : Except DecodeError α → Option DecodeError
  | .error e => some e
  | .ok _ => none

/-- `true` iff a stream decodes to exactly `ms`. -/
private def streamIs {α : Type} [DecidableEq α] (r : Except DecodeError (List α)) (ms : List α) : Bool :=
  match r with
  | .ok xs => xs == ms
  | .error _ => false

/-- Decode a whole frame buffer as one message. -/
private def roundTrip {α : Type} (c : Codec α) (cap : Nat) (m : α) : Option α :=
  match decodeFrame c cap (encodeFrame c m) 0 with
  | .ok m' _ => some m'
  | _ => none

private def sampleGlyph : Glyph :=
  { text := "fi", origin := ⟨-3/7, 1000000⟩, box := ⟨0, -1/5, 12, 8⟩, fontSize := 10, dir := 1,
    visible := false, item := 3, seq := 70000 }

private def sampleResponses : List Response :=
  [.docInfo 12 true false, .pageInfo "iv" (612) (792/7) 3, .image 2 1 ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩ true,
   .image 1 1 ⟨#[9, 8, 7, 6]⟩ false,
   .text "Hello\nworld" [sampleGlyph, { sampleGlyph with text := "é", visible := true }],
   .outline [⟨"Intro", 0, .page 0 .fit, some (-3)⟩,
     ⟨"Sec", 1, .page 4 (.xyz (some ⟨-125, 1⟩) none (some ⟨15, 1⟩)), none⟩,
     ⟨"Odd", 2, .danglingDest (.unknown [70, 111, 111]), some 0⟩],
   .links [⟨⟨1, 2, 3, 4⟩, .uri "https://example.org"⟩, ⟨⟨0, 0, 0, 0⟩, .action "Launch"⟩,
     ⟨⟨5, 5, 6, 6⟩, .unresolved "chap1"⟩, ⟨⟨1, 1, 2, 2⟩, .none⟩],
   .error .malformed "bad", .bye,
   .pageIndex [⟨"H", "", ⟨100, 698, 107, 708⟩, 0⟩, ⟨"i", " ", ⟨1/3, -2, 5, 7/2⟩, 1⟩] [0, 1]
     [false, true],
   .viewLinks [⟨⟨1, 2, 3, 4⟩, .goto 3 (some (-1/2)) none⟩, ⟨⟨0, 0, 1, 1⟩, .uri "https://a.b/%20"⟩,
     ⟨⟨0, 0, 1, 1⟩, .badPage⟩, ⟨⟨0, 0, 1, 1⟩, .unresolved "x"⟩, ⟨⟨0, 0, 1, 1⟩, .other "Launch"⟩,
     ⟨⟨0, 0, 1, 1⟩, .none⟩]]

private def sampleRequests : List Request :=
  [.openDoc ⟨#[37, 80, 68, 70]⟩ false, .info, .pageInfo 0, .render 2 (3/2) 1 none,
   .render 0 1 0 (some { known := [(5, 0), (6, 0)], off := [(6, 0)] }), .text 0 true,
   .outline, .links 300, .quit, .pageIndex 4 none, .pageIndex 0 (some { known := [(1, 2)] }),
   .viewLinks 7]

#guard sampleRequests.all fun m => roundTrip request (requestCap {}) m == some m
#guard sampleResponses.all fun m => roundTrip response (responseCap {}) m == some m
-- A stream of frames decodes back to the list.
#guard streamIs (decodeStream request (requestCap {}) (encodeFrames request sampleRequests)) sampleRequests
#guard streamIs (decodeStream response (responseCap {}) (encodeFrames response sampleResponses)) sampleResponses
-- Task 13.4d: the completeness flag survives a round trip, and a partial image is another message.
#guard roundTrip response (responseCap {}) (.image 1 1 ⟨#[9, 8, 7, 6]⟩ false) ==
  some (.image 1 1 ⟨#[9, 8, 7, 6]⟩ false)
#guard roundTrip response (responseCap {}) (.image 1 1 ⟨#[9, 8, 7, 6]⟩ false) !=
  some (.image 1 1 ⟨#[9, 8, 7, 6]⟩ true)
-- Every strict prefix of a frame is incomplete.
#guard let f := encodeFrame response (sampleResponses[4]?.getD .bye)
  (List.range f.size).all fun k => match decodeFrame response (responseCap {}) (f.extract 0 k) 0 with
    | .incomplete => true
    | _ => false
-- Malformed payloads are errors: tag 0, unknown tag 9, truncated field, trailing byte, bad UTF-8,
-- zero denominator, an over-long number, a list count above the bytes left.
#guard errOf (decodeBody request ⟨#[0]⟩) == some (.badTag 1 0)
#guard errOf (decodeBody request ⟨#[17]⟩) == some (.badTag 1 17)
#guard errOf (decodeBody request ⟨#[3]⟩) == some (.truncated 1)
#guard errOf (decodeBody request ⟨#[2, 0]⟩) == some (.trailing 1)
#guard errOf (decodeBody request ⟨#[1, 5, 1, 2]⟩) == some (.truncated 2)
#guard errOf (decodeBody response ⟨#[7, 1, 2, 0xC3, 0x28]⟩) == some (.badValue 2)
#guard errOf (decodeBody request ⟨#[4, 0, 2, 0]⟩) == some (.badValue 2)
#guard errOf (decodeBody request (⟨#[3]⟩ ++ ⟨(List.replicate 25 (0x80 : UInt8)).toArray⟩)) == some (.badValue 21)
#guard errOf (decodeBody response ⟨#[6, 100, 1]⟩) == some (.badValue 1)
#guard errOf (decodeBody request ⟨#[1, 0, 2]⟩) == some (.badValue 2)
-- An over-long frame header is an error, not a wait for more bytes.
#guard match decodeFrame request 10 (header 11 ++ ⟨#[2]⟩) 0 with
  | .error (.tooLong 11 10) => true
  | _ => false
-- Task 13.13a: document facts and attachments.
private def sampleOrder : List Doc.OptionalContent.Order :=
  [.node (some [72]) [.group (5, 0), .node none [], .node none [.group (6, 0)]], .group (5, 0)]

private def sampleFacts : DocFacts :=
  { pages := [⟨⟨0, 0, 612, 792⟩, 0, "i", 4090⟩, ⟨⟨-10, 5 / 2, 300, 400⟩, 3, "A-2 ü", 0⟩]
    openSettings :=
      { layout := some .twoPageRight, mode := some .useOC,
        dest := some ⟨some [65], .ref 4 0, some 1, .xyz (some ⟨15, 1⟩) none none⟩,
        prefs := { hideToolbar := true, direction := .r2l, nonFullScreen := .useThumbs },
        title := some [0xFE, 0xFF, 0, 65],
        issues := [.badValue "PageMode", .actionIgnored [74, 83], .destUnresolved [],
          .destNotInDocument, .titleTooLong] }
    layers := some ⟨[⟨(5, 0), [76], true⟩, ⟨(6, 0), [], false⟩], [68], .unchanged, [(5, 0)], [],
      flatten sampleOrder, [[(5, 0), (6, 0)]], [(6, 0)]⟩
    attachments :=
      { entries := [{ name := "a.txt", fileName := "a.txt", size := some 3, stream := some (7, 0) },
          { name := "x", fileName := "x", page := some 2, problem := some .notEmbedded }],
        icons := [⟨0, Doc.Rect.ofCorners ⟨1, 0⟩ ⟨25, 1⟩ ⟨-3, 0⟩ ⟨4, 0⟩, 0⟩], warnings := 2,
        truncated := true }
    protection := { methods := some (.rc4, .aesv2), sig := .certified 2 }
    saved := [⟨⟨1, 0, .green, .highlight [⟨1, 2, 3, 4⟩]⟩, some (9, 0), some (10, 0), "c", some 2,
        "D:20261204"⟩,
      ⟨⟨3, 1, .red, .ink [[⟨0, 0⟩, ⟨1 / 3, 2⟩], []] 2 50 (1, 2, 3)⟩, none, none, "", none, ""⟩]
    marks := [⟨2, 0, .yellow, .note "n" (.point ⟨5, 6⟩)⟩,
      ⟨5, 0, .pink, .note "q" (.quads [⟨0, 0, 1, 1⟩])⟩,
      ⟨4, 0, .blue, .freeText "t" ⟨7, 8⟩ 12 (0, 0, 255)⟩] }

#guard roundTrip response (responseCap {}) (.docFacts sampleFacts) == some (.docFacts sampleFacts)
#guard roundTrip response (responseCap {}) (.docFacts { sampleFacts with layers := none }) ==
  some (.docFacts { sampleFacts with layers := none })
#guard roundTrip response (responseCap {}) (.attachment ⟨#[0, 1, 255]⟩) ==
  some (.attachment ⟨#[0, 1, 255]⟩)
#guard roundTrip request (requestCap {}) .docFacts == some .docFacts
#guard roundTrip request (requestCap {}) (.attachment 1023) == some (.attachment 1023)
-- Task 13.59: the `/Annots` count travels with each page (any count below 2^140); the others on
-- a page are the count minus our scanned entries and their popups (page 0: one highlight with a
-- popup), never below 0, and 0 off the document.
#guard let f := { sampleFacts with pages := [⟨⟨0, 0, 1, 1⟩, 1, "", 2 ^ 100⟩] }
  roundTrip response (responseCap {}) (.docFacts f) == some (.docFacts f)
#guard sampleFacts.oursOn 0 == 2 && sampleFacts.oursOn 1 == 1 && sampleFacts.oursOn 2 == 0
#guard sampleFacts.othersOn 0 == 4088 && sampleFacts.othersOn 1 == 0 && sampleFacts.othersOn 2 == 0
-- A facts answer cut before the last page's count is refused.
#guard let b := response.enc (.docFacts { sampleFacts with pages := [⟨⟨0, 0, 1, 1⟩, 1, "x", 3⟩] })
  (decodeBody response (b.extract 0 (b.size - 1))).toOption.isNone
-- `/Order` comes back from its flattened form (also checked by `unflatten_flatten`).
#guard flatten (unflatten (flatten sampleOrder)) == flatten sampleOrder
#guard flatten sampleOrder ==
  [.node none 2, .node (some [72]) 3, .group (5, 0), .node none 0, .node none 1, .group (6, 0),
   .group (5, 0)]
-- A malformed flattened form gives no entries (a count above the items, items left over).
#guard (unflatten [.node none 2, .group (1, 0)]).length == 0
#guard (unflatten [.node none 0, .group (1, 0)]).length == 0
#guard (unflatten [.group (1, 0)]).length == 0
-- Task 13.59: a decimal scale above `maxDecimalScale` is refused before any power is computed
-- (a rectangle's corner with scale 2^30 used to abort the process in `Doc.numLe`).
#guard errOf (decodeBody rect ((pair (pair int nat) (pair decimal (pair decimal decimal))).enc
  ((1, 2 ^ 30), ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩))) == some (.badValue 0)
#guard !decimal.valid ⟨1, maxDecimalScale + 1⟩ && decimal.valid ⟨1, maxDecimalScale⟩
#guard (decodeBody decimal (decimal.enc ⟨-7, maxDecimalScale⟩)).toOption == some ⟨-7, maxDecimalScale⟩
-- A rectangle with its corners out of order is refused; a tag beyond the last is refused.
#guard errOf (decodeBody rect ((pair decimal (pair decimal (pair decimal decimal))).enc
  (⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩))) == some (.badValue 0)
#guard errOf (decodeBody response ⟨#[18]⟩) == some (.badTag 1 18)
#guard errOf (decodeBody request ⟨#[12]⟩) == some (.truncated 1)
#guard errOf (decodeBody request ⟨#[11, 0]⟩) == some (.trailing 1)
-- Every strict prefix of a facts frame is incomplete; the facts stream decodes back.
#guard let f := encodeFrame response (.docFacts sampleFacts)
  (List.range f.size).all fun k => match decodeFrame response (responseCap {}) (f.extract 0 k) 0 with
    | .incomplete => true
    | _ => false
#guard streamIs (decodeStream response (responseCap {})
  (encodeFrames response [.docFacts sampleFacts, .attachment ⟨#[7]⟩, .attachment .empty]))
  [.docFacts sampleFacts, .attachment ⟨#[7]⟩, .attachment .empty]
-- A facts answer above the cap is replaced by a `responseTooLarge` error.
#guard match decodeFrame response (responseCap {}) (frameResponse { maxPageSide := 0 }
    (.docFacts { sampleFacts with pages := List.replicate 70000 ⟨⟨0, 0, 612, 792⟩, 0, "label", 7⟩ })) 0 with
  | .ok (.error .responseTooLarge _) _ => true
  | _ => false
-- Task 13.13b: save, strict check and preview.
private def sampleStore : App.Marks.Store :=
  { marks := #[⟨1, 0, .green, .highlight [⟨1, 2, 3, 4⟩]⟩, ⟨2, 0, .yellow, .note "c ü" (.quads [⟨1, 2, 3, 4⟩])⟩,
      ⟨3, 1, .red, .ink [[⟨0, 0⟩, ⟨1 / 3, 2⟩]] 2 50 (1, 2, 3)⟩]
    nextId := 7, saved := [1, 5], base := [⟨5, 2, .pink, .freeText "t" ⟨7, 8⟩ 12 (0, 0, 255)⟩] }

private def sampleSave : List Request :=
  [.saveBuild sampleStore "D:20261205120000Z" ⟨#[0, 1, 2, 255]⟩, .saveBuild {} "" .empty,
   .strictCheck ⟨#[37, 80, 68, 70]⟩ sampleStore [1, 2, 300000] [5], .strictCheck .empty {} [] [],
   .preview sampleStore "D:20261205120000Z", .preview {} ""]

private def sampleSaveAnswers : List Response :=
  [.saveUpdate ⟨#[10, 37, 37]⟩ [1, 2] [5], .saveUpdate .empty [] [],
   .checked sampleStore.marks.toList, .checked [], .preview none, .preview (some ⟨#[1, 2, 3]⟩),
   .preview (some .empty)]

#guard sampleSave.all fun m => roundTrip request (requestCap {}) m == some m
#guard sampleSaveAnswers.all fun m => roundTrip response (responseCap {}) m == some m
#guard streamIs (decodeStream request (requestCap {}) (encodeFrames request sampleSave)) sampleSave
#guard streamIs (decodeStream response (responseCap {}) (encodeFrames response sampleSaveAnswers))
  sampleSaveAnswers
-- An empty update and no preview are other messages than an error or an empty preview.
#guard roundTrip response (responseCap {}) (.preview none) != some (.preview (some .empty))
-- Every strict prefix of a save request and of an update frame is incomplete.
#guard let f := encodeFrame request (sampleSave[2]?.getD .quit)
  (List.range f.size).all fun k => match decodeFrame request (requestCap {}) (f.extract 0 k) 0 with
    | .incomplete => true
    | _ => false
#guard let f := encodeFrame response (sampleSaveAnswers[0]?.getD .bye)
  (List.range f.size).all fun k => match decodeFrame response (responseCap {}) (f.extract 0 k) 0 with
    | .incomplete => true
    | _ => false
-- Malformed: a store whose mark count exceeds the bytes left, a truncated seed, a trailing byte,
-- a preview option tag 2, an update cut inside its id list.
#guard errOf (decodeBody request ⟨#[13, 100]⟩) == some (.badValue 1)
#guard errOf (decodeBody request ((request.enc (.saveBuild {} "" ⟨#[1, 2]⟩)).extract 0 7)) ==
  some (.truncated 7)
#guard errOf (decodeBody request ((request.enc (.preview {} "")).push 0)) == some (.trailing 6)
#guard errOf (decodeBody response ⟨#[15, 2]⟩) == some (.badTag 2 2)
#guard errOf (decodeBody response ⟨#[13, 0, 2, 1]⟩) == some (.badValue 2)
-- The store comes back field for field (the marks array, the next id, the saved ids and marks).
#guard match decodeBody request (request.enc (.preview sampleStore "d")) with
  | .ok (.preview s _) => s.marks.size == 3 && s.nextId == 7 && s.saved == [1, 5] && s.base.length == 1
  | _ => false
-- Startup arguments: the default limits and a changed one round-trip through `--limits=`;
-- flags parse back; unknown flags and bad values are refused.
#guard (limitsOfHex? (limitsHex {})).map (·.maxPageSide) == some 16384
#guard (limitsOfHex? (limitsHex { maxPageSide := 77, maxOCDepth := 3 })).map
  (fun l => (l.maxPageSide, l.maxOCDepth, l.maxInputBytes)) == some (77, 3, 1 <<< 30)
#guard (limitsOfHex? "zz").isNone && (limitsOfHex? "0").isNone && (limitsOfHex? "").isNone
private def sampleStart : StartConfig :=
  { noSubst := true, home := some "/Users/a b", fontDirs := ["/x", "/y=z"], stallMs := 5,
    limits := { maxPageSide := 9 } }

#guard match StartConfig.ofArgs sampleStart.toArgs.toList with
  | .ok c => c.noSubst && c.home == some "/Users/a b" && c.fontDirs == ["/x", "/y=z"] &&
      c.stallMs == 5 && c.limits.maxPageSide == 9
  | .error _ => false
#guard match StartConfig.ofArgs [] with
  | .ok c => !c.noSubst && c.home.isNone && c.fontDirs.isEmpty && c.stallMs == 0
  | .error _ => false
#guard (match StartConfig.ofArgs ["--evil"] with | .error _ => true | .ok _ => false)
#guard (match StartConfig.ofArgs ["--limits=abc"] with | .error _ => true | .ok _ => false)
-- Out-of-range numbers are not valid (so the worker never sends them).
#guard !request.valid (.pageInfo (2 ^ 140)) && request.valid (.pageInfo (2 ^ 140 - 1))
#guard (frameRequest {} (.pageInfo (2 ^ 140))).isNone
-- Task 14.9: signature verification.
private def sampleVerdict : WireVerdict :=
  { fieldName := some ⟨#[0xFE, 0xFF, 0, 83]⟩, page := some 0, subFilter := some "adbe.pkcs7.detached",
    summary := .validTrailer [.root, .info] 2, byteRange := .ok 100 300 4000,
    coverage := .ok 1 2 [(3, .changed), (8, .added), (9, .freed)], cms := .ok, digest := .ok,
    signature := .ok, ess := .absent, keyMatch := .same,
    chain := some ⟨.trusted, "ok", ["C=DE, CN=Signer ü", "CN=Root"]⟩, revocation := .notChecked,
    signingTime := some ⟨false, "261205120000Z"⟩, dictTime := some "D:20261205".toUTF8,
    signer := some "C=DE, CN=Signer ü", signerName := some "Signer ü",
    warnings := [.sha1Digest, .sha1Certificate 1, .weakRsaKey 0 1024],
    trailerChanges := [⟨.root, "1 0 R", "11 0 R"⟩, ⟨.info, "absent", "<< >>"⟩], trailing := 0 }

private def sigVariants : List WireVerdict :=
  [{ sampleVerdict with
      summary := .notTrusted (some .expired) "certificate 0 has expired",
      chain := some ⟨.expired, "certificate 0 has expired", []⟩, signerName := none },
   { sampleVerdict with
      summary := .invalid "ByteRange: overlap", byteRange := .bad "overlap" "",
      coverage := .notChecked, cms := .notChecked, digest := .notChecked,
      signature := .notChecked, ess := .absent, keyMatch := .unknown "not checked", chain := none,
      signingTime := none, dictTime := none, signer := none, warnings := [], trailerChanges := [] },
   { sampleVerdict with
      summary := .unsupported "SubFilter x is not supported",
      coverage := .bad "prefix-not-strict" "malformed input at byte 7: x",
      cms := .unsupported "SubFilter x is not supported", digest := .unsupported "md5",
      signature := .invalid "bad", ess := .mismatch "m", keyMatch := .different },
   { sampleVerdict with summary := .validWhole, digest := .inSignature, ess := .unsupported "u" },
   { sampleVerdict with summary := .validChanged 3, digest := .mismatch, ess := .ok },
   { sampleVerdict with
      summary := .validUnshown 215, trailing := 215, chain := some ⟨.unsupported, "x", []⟩,
      cms := .invalid "c", signature := .unsupported "s" },
   { sampleVerdict with
      summary := .notTrusted none "no signer certificate", chain := none, fieldName := none,
      page := none, subFilter := none }]

private def sampleSigAnswers : List Response :=
  [.sigVerdicts [sampleVerdict], .sigVerdicts [], .sigVerdicts sigVariants,
   .sigNotVerified "malformed input at byte 0: no %%EOF", .sigNotVerified ""]

private def sampleSigRequests : List Request :=
  [.verifySigs [] 0, .verifySigs [⟨#[0x30, 0x82, 1, 2]⟩, .empty] 1796731200,
   .verifySigs [⟨#[1]⟩] (-62135596800)]

#guard sampleSigRequests.all fun m => roundTrip request (requestCap {}) m == some m
#guard sampleSigAnswers.all fun m => roundTrip response (responseCap {}) m == some m
#guard streamIs (decodeStream response (responseCap {}) (encodeFrames response sampleSigAnswers))
  sampleSigAnswers
#guard streamIs (decodeStream request (requestCap {}) (encodeFrames request sampleSigRequests))
  sampleSigRequests
-- "Not verified" is another message than an empty verdict list.
#guard roundTrip response (responseCap {}) (.sigNotVerified "") != some (.sigVerdicts [])
-- Every strict prefix of a verdict frame and of a verifySigs frame is incomplete.
#guard let f := encodeFrame response (sampleSigAnswers[0]?.getD .bye)
  (List.range f.size).all fun k => match decodeFrame response (responseCap {}) (f.extract 0 k) 0 with
    | .incomplete => true
    | _ => false
#guard let f := encodeFrame request (sampleSigRequests[1]?.getD .quit)
  (List.range f.size).all fun k => match decodeFrame request (requestCap {}) (f.extract 0 k) 0 with
    | .incomplete => true
    | _ => false
-- Malformed: a verifySigs without its fields, an anchor count above the bytes left, a trailing
-- byte; a verdict list cut short; a summary tag 7; a container status tag 4; bad UTF-8 in the
-- reason of "not verified"; an unknown chain status.
#guard errOf (decodeBody request ⟨#[16]⟩) == some (.truncated 1)
#guard errOf (decodeBody request ⟨#[16, 100]⟩) == some (.badValue 1)
#guard errOf (decodeBody request ((request.enc (.verifySigs [] 5)).push 0)) == some (.trailing 3)
#guard let b := response.enc (.sigVerdicts [sampleVerdict])
  (decodeBody response (b.extract 0 (b.size - 1))).toOption.isNone
#guard errOf (decodeBody summary ⟨#[7]⟩) == some (.badTag 1 7)
#guard errOf (decodeBody cmsStatus ⟨#[4]⟩) == some (.badTag 1 4)
#guard errOf (decodeBody response ⟨#[17, 2, 0xC3, 0x28]⟩) == some (.badValue 1)
#guard errOf (decodeBody chainStatus ⟨#[5]⟩) == some (.badValue 0)
-- The wire texts: the summary, headline, notes, field name, /M and a trailer change.
#guard sampleVerdict.summaryText == "valid, trailer /Root, /Info and 2 objects changed after signing"
#guard sampleVerdict.headline ==
  "valid, trailer /Root, /Info and 2 objects changed after signing; revocation not checked"
#guard sampleVerdict.notes.take 2 ==
  ["revocation not checked", "the signing time is the signer's claim (not verified)"]
#guard sampleVerdict.notes.length == 6
#guard sampleVerdict.fieldText == some "S" && sampleVerdict.dictTimeText == some "D:20261205"
#guard (sampleVerdict.trailerChanges.map WireTrailerChange.text) ==
  ["trailer /Root: 1 0 R → 11 0 R", "trailer /Info: absent → << >>"]
-- Anchors within the limits; a request with more is refused by `anchorsOk`.
#guard anchorsOk {} [] && anchorsOk {} (List.replicate 1024 ⟨#[1, 2]⟩) &&
  !anchorsOk {} (List.replicate 1025 .empty) &&
  !anchorsOk { maxSigAnchorBytes := 3 } [⟨#[1, 2]⟩, ⟨#[3, 4]⟩] &&
  anchorsOk { maxSigAnchorBytes := 4 } [⟨#[1, 2]⟩, ⟨#[3, 4]⟩]
#guard (frameRequest {} (.verifySigs (List.replicate 3 ⟨#[1, 2, 3]⟩) (2 ^ 62))).isSome
-- The new limits travel through `--limits=`.
#guard (limitsOfHex? (limitsHex { maxSigAnchors := 7, maxSigAnchorBytes := 9 })).map
  (fun l => (l.maxSigAnchors, l.maxSigAnchorBytes, l.maxCertBag)) == some (7, 9, 32)

end SafePdf.Shell.Worker.Protocol
