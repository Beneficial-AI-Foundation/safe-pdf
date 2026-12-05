# String payloads: representation (spike 13.67a)

Task 13.67a (Phase 13, part of 13.67) measured what the string payloads cost, compared the
ways to store them, and prototyped the most promising one. This note gives the recommendation
and the plan for 13.67b. The prototype is on the local branch `proto-13.67a-bytearray` of the
13.67a worktree. It was not merged.

## The problem

`Token.litString`, `Token.hexString` and `PdfObject.string` hold a `List UInt8`. Each list cell
takes 24 bytes of heap, and the lexer builds the reversed accumulator and then its `reverse`.
So a decoded string costs about 25 bytes of heap per byte. 13.52, 13.56, 13.61 and 13.64 bounded
every other token kind (unterminated strings, numbers, keywords, names). Strings are left, and
they cannot get a length cap: real files carry large strings (signature `/Contents`, `Indexed`
lookup tables, `/ID`, JavaScript, embedded data in annotations).

Before (phase tip `10c7298`), `inspect FILE pages` peak RSS:

| input (64 MiB token in the page dictionary) | decoded bytes | peak RSS |
|---|---|---|
| literal string `(lll…)` | 64 MiB | 1,670,976 KB (25 B per decoded byte) |
| hex string `<444…>` | 32 MiB | 885,056 KB (26 B per decoded byte) |
| same size file, string only in an unlexed content stream (floor) | — | 203,584 KB |

## Inventory (phase tip `10c7298`)

Textual uses (`grep -c` per file; `.string` counts constructor uses and patterns):

* `PdfObject.string` / `.string`: **125 uses in 32 files**. The largest counts: `Core/Doc/Nav` 18,
  `Core/Write/Annots` 16, `Tests/WriteAnnots` 9, `Spec/Object` 6, `Core/Doc/OptionalContent` 6,
  `Core/Object`, `Core/ObjParse`, `Core/Crypt`, `Core/Annot` 5 each, then `Shell/App/Save`,
  `Core/Print`, `Core/Content/Ops`, `Core/Content/Interp` 4 each, and 1 to 3 in 19 more files
  (`Spec/RoundTrip`, `Core/Write/Incremental`, `Core/Doc`, `Core/Content/Run`,
  `Tests/WriteIncremental`, `Spec/RepairAgreeExt`, `Spec/Content`, `Shell/Views/Objects`,
  `Core/Write/Encrypt`, `Core/Doc/OpenSettings`, `Core/Doc/Attachments`, `Tests/RasterImage`,
  `Tests/ObjRender`, `Tests/JPX`, `Tests/Crypt`, `Spec/RepairAgreeEncComp`,
  `Core/Xref/ObjStmDecode`, `Core/Xref/ObjStm`, `Api`).
* `Token.litString`: **37 uses in 10 files**. `Token.hexString`: **35 uses in 10 files**. Both
  appear in `Spec/Object` (11 and 12 uses), `Spec/Lex`, `Core/Lex`, `Core/Print`, `Core/ObjParse`,
  `Core/Font/CMap`, `Core/Content/Ops`, `Spec/RoundTrip`, `Spec/ObjEquiv` and `Core/Token`. Most
  of these are `#guard`s.
* The list scanners behind the payloads (`litStr`, `hexStr`, `litBody`, `hexBody`,
  `packNibbles`, `hexBytes`): `Spec/LexEquiv` 78, `Spec/Lex` 47, `Core/Lex` 18 outside the
  definitions, `Spec/PrefixStable` 17, `Spec/RoundTrip` 14, `Core/Annot` 5, `Core/Print` 3,
  `Tests/ObjRender` 3, `Core/Write/Annots` 1.

**Theorems.** 27 theorems mention a string constructor in their statement or proof: `Spec/Object` 6
(`sound_aux`, `Parses.*`), `Core/Write/Annots` 5 (`IsAnnot.lookup`, `mkAnnot_lookup`,
`freeTextDict_shape`, `inkDict_shape`, `string_canonical`), `Core/Doc/Nav` 4, `Spec/RoundTrip` 4
(`lex_hex`, `lex_tok`, `printTokens_printable`, `parses_print`), `Core/Doc` 3, `Core/Object` 2
(`eq_of_beq`, `beq_self`), and one each in `Core/Crypt` (`decryptObj_depth`),
`Core/Write/Incremental` and `Spec/ObjEquiv`. Two inductive relations have string constructors:
`Spec.Object.Parses` (`litString`, `hexString`) and `Spec.Content.SimpleStep` (`dquote`,
`dquoteNoFont`). Almost all of these use the payload only as an opaque value: a `cases`
alternative, `simp [beq]`, an equality of lookups. The only `List UInt8` reasoning on a payload
is in the lexer layer: `LexEquiv.hexStr_eq` and `litStr_eq` (an accumulator `reverse ++`),
`PrefixStable.litStr_ext` and `hexStr_ext`, and `RoundTrip.hexBody_print`, `packNibbles_nibbles`
and `lex_hex` (list induction over the payload). No `decide` runs on a string payload.
`OpenSettings.titleOf_le` uses `List.length`.

## Options

1. **`ByteArray` payload in the shared types** (recommended). `Token.litString`,
   `Token.hexString` and `PdfObject.string` take a `ByteArray`. The spec keeps computing lists and
   wraps them with `List.toByteArray`. Proofs see a payload as `s.data.toList`, using the core simp
   lemma `List.toList_data_toByteArray` and a one-line project lemma
   `toByteArray_data_toList : a.data.toList.toByteArray = a`. The core lexer keeps the list
   scanners `litStr`/`hexStr` as the proved reference and adds packed copies `litStrB`/`hexStrB`,
   reached only through the existing `@[csimp] tokenOf_eq_tokenOfF`. The cost is 1 byte per
   decoded byte, plus a transient copy while the array grows unless it is pre-sized (below).
   Since `Token` and `PdfObject` are shared by Spec and Core, there is no type split.
2. **A slice (offset, length) of the input.** Rejected. A literal string with escapes or line
   ends, and every hex string, is not a slice of its input: decoded bytes differ from raw bytes.
   So this needs a raw-or-decoded sum with a lazy decode. An object would also depend on its
   buffer. Object streams decode into a fresh buffer per stream, so a slice must carry that
   buffer. Decryption replaces the bytes, so encrypted files materialise every string anyway.
   Strings built by the writer (`Write/Annots`, `Incremental.bumpId`) have no input at all.
   `PdfObject` equality would become relative to the input, and the round-trip and
   repair-agreement theorems would need new statements. The most it can save is the one copy
   option 1 keeps, and the measurements below show that copy is already near the floor.
3. **`List UInt8` in Spec, `ByteArray` in Core, with an equivalence.** Rejected. `PdfObject` is
   one nested inductive (with a hand-written `beq`/`Repr`) shared by the spec relations
   (`Parses`, `SimpleStep`, the RoundTrip and RepairAgree theorems) and by all of Core. Splitting
   it means a second object type, a translation function, and commuting lemmas for every
   theorem over objects. Option 1 already gives Spec its list view (`s.data.toList`) for free.
4. **A length cap** (like `maxNameLen`). Rejected as the fix, because it changes what a valid
   file means and legitimate strings are large. It could be added later as a `Limits` field, but
   a string under the cap would still cost 25 B per byte.
5. **A slice that shares the input for escape-free literals** (`Subarray`-like). Not worth it:
   it has the complexity of option 2, and it gains less than 64 MiB over option 1.

## Prototype and measurements

Branch `proto-13.67a-bytearray` implements option 1 for the lexer, the parser and the printer,
plus the consumer edits that make `inspect`, `tests`, `fuzz`, `macosFfi`, `worker` and
`viewer-dev` build. It has no `sorry` and adds no axioms. It is two commits:

* `6f44eab`: 31 files (+254 −117), with a temporary global `Coe (List UInt8) ByteArray`.
* `6626cb1`: drops the coercion. It adds 47 explicit `.toByteArray` in 13 files (`Write/Annots`
  14 lines, `Tests/WriteAnnots` 8, `Doc/Nav` `#guard`s 7, the lexer `#guard`s, `Crypt`,
  `Write/Encrypt`, `Write/Incremental`, `Xref/ObjStm*` tests, `RepairAgreeExt`). It needs no
  proof edit. In total: 35 files, +298 −165.

The branch also adds a `Repr ByteArray` instance in `Core/Object.lean`, which core Lean 4.36
lacks.

* `Core/Lex.lean`: `tokenOf` wraps the list result (`.litString s.toByteArray`). New: `pushOptB`,
  `litStrB`, `hexStrB` (packed accumulators), `hexEnd`, and `tokenOfS`, which `tokenOfF` now
  calls. `tokenOfS` pre-sizes the array from the allocation-free scans `litEnd` (moved up) and
  `hexEnd`. New theorems: `litStrB_eq`, `hexStrB_eq`, `tokenOfS_eq`, `pushOptB_rev`,
  `data_toList_push`, `toByteArray_data_toList`, about 70 lines. The capacity is only a runtime
  hint: `ByteArray.emptyWithCapacity c` is definitionally `ByteArray.empty`, so the proofs never
  see it.
* `Spec/Lex.lean`: `.litString s.toByteArray`, `.hexString (packNibbles ns).toByteArray`.
* Unchanged and green: `Spec/LexEquiv` (`next_eq`, `hexStr_eq`, `litStr_eq`), `Spec/ObjEquiv`,
  `Spec/PrefixStable`, `Core/ObjParse`, and the RepairAgree files' proofs. The `Write/Annots`
  theorems keep their proofs, and their statements gain `.toByteArray`.
* Proof edits: `RoundTrip.lex_hex` (binder `s : ByteArray`, 3 proof lines go through
  `s.data.toList`), `OpenSettings.titleOf_le` (1 line, `ByteArray.size_data`), and the binders
  of `Parses.litString`/`hexString` and `SimpleStep.dquote`/`dquoteNoFont`.
* Consumers: `.data.toList` where a list is still wanted (Nav, OptionalContent, Annot,
  Attachments, CMap, Api, Views/Objects, Save). This is quick for a prototype, but in compiled
  code 13.67b should use `ByteArray.toList` or packed operations instead (see the content rows
  below). `Interp` already uses `ByteArray.toList` in the measured build. `Crypt.getStr`/`id0Of`
  and `Run.lookupBytes` lose their list-to-array copy. `u.length` becomes `u.size`.

Peak RSS (`/usr/bin/time -v .lake/build/bin/inspect FILE VIEW`; files from `gen.py` with a
67,108,864-byte token):

| file / view | before | prototype, unsized push | prototype, pre-sized |
|---|---|---|---|
| literal in page dict / `pages` | 1,670,976 KB, 1.52 s | 346,432 KB, 0.52 s | **205,328 KB**, 0.72 s |
| literal in page dict / `text` | 1,671,040 KB | 346,432 KB | **205,632 KB** |
| hex in page dict / `pages` | 885,056 KB, 1.11 s | 238,032 KB, 0.72 s | **205,120 KB**, 0.99 s |
| hex in page dict / `text` | 885,072 KB | 238,464 KB | **205,648 KB** |
| floor: same-size file, string in an unlexed stream / `pages` | 203,584 KB | 203,584 KB | 203,584 KB |
| literal in content stream / `text` | 1,757,248 KB | 2,251,056 KB with `s.data.toList` in `Interp` | 1,726,784 KB with `ByteArray.toList` |
| hex in content stream / `text` | 969,552 KB | 1,168,192 KB with `s.data.toList` | 906,048 KB with `ByteArray.toList` |

* Pre-sized, a 64 MiB string in a dictionary costs about what the floor costs: 8× and 4.3× less
  than before. Without pre-sizing, the doubling `push` peaks at the old array plus the doubled
  new one.
* Content-stream strings do not gain yet. `Interp` turns the payload back into a list for
  `TextPart.str : List UInt8`. Done with `s.data.toList`, that is a **regression** (+28 %):
  compiled `ByteArray.data` boxes every byte into an 8-byte `Array` cell before the list is
  built. Done with `ByteArray.toList` it is at parity. The gain for content needs
  `TextPart.str : ByteArray`, and font decoding by index (follow-up 13.67c).
* Output: `inspect` `pages`, `text` and `objects` are identical before and after on all 141
  test PDFs and the 6 generated files (441 comparisons).
* Tests: `lake exe tests` passes on both prototype commits: 49 suites, 0 FAIL (incl. `scaling`; `worker-confinement` needs `lake build worker-probe` first). The single-file check of `Core/Lex.lean` takes 655 MB and 10.6 s.

## Recommendation

Use **option 1**: a `ByteArray` payload in `Token.litString`, `Token.hexString` and
`PdfObject.string`, shared by Spec and Core.

* Spec definitions produce `l.toByteArray`. Spec statements and proofs read a payload as
  `s.data.toList`.
* The core lexer keeps the list scanners as the reference. The packed scanners are reached
  through `tokenOfF`/`tokenOfS` and pre-sized from `litEnd`/`hexEnd`.
* Compiled consumers must never call `s.data.toList`. They use `ByteArray` operations, index
  loops, or `ByteArray.toList` where a short list is really needed.
* No global coercion in the end state. Writer and test sites write `.toByteArray` explicitly, so
  no O(n) copy hides in a statement or in compiled code. `Repr ByteArray` stays as one small
  instance in `Core/Object.lean`, because core Lean 4.36 has none.

## Plan for 13.67b (files in order)

1. `Core/Object.lean`: `string (s : ByteArray)`; `reprAux` via `s.data.toList`; `beq` keeps
   `a == b` (core has `LawfulBEq ByteArray`, so `eq_of_beq`/`beq_self` go through unchanged);
   `Repr ByteArray`; `toByteArray_data_toList` and `data_toList_push` (move them here from
   Lex).
2. `Core/Token.lean`: the two constructors take `ByteArray`.
3. `Core/Lex.lean`: as in the prototype (copy `pushOptB` … `tokenOfS_eq` from the branch).
   Fix the `#guard`s: a list literal does not coerce, so write `[…].toByteArray`. Add
   `#guard`s for `tokenOfS` against `tokenOf` on strings with escapes, nesting, CR LF, an odd
   hex digit count and unterminated input.
4. `Spec/Lex.lean`: wrap the two results and fix the `#guard`s. Check that `Spec/LexEquiv`,
   `Spec/PrefixStable`, `Spec/ObjEquiv` and `Spec/ContentTokenize` build unchanged.
5. `Spec/Object.lean`: `Parses.litString`/`hexString` binders take `ByteArray`. `Core/ObjParse`,
   `Core/Content/Ops`: guards only.
6. `Core/Print.lean`: `tokBytes` via `s.data.toList` (a spec-level printer). `Spec/RoundTrip.lean`:
   `lex_hex` as in the prototype.
7. Core consumers: `Crypt` (`getStr`, `id0Of` drop `bytesOf`; better, make `stringFn` and
   `decryptObj` take `ByteArray → Except Error ByteArray`, since `decryptBytes` is already
   packed, which removes two copies per encrypted string), `Doc/Nav` (URI and named
   destinations: `.size`; keys via `.data.toList` or a packed compare), `Doc/OptionalContent`,
   `Doc/OpenSettings` (`titleOf_le`), `Doc/Attachments`, `Annot`, `Font/CMap`,
   `Content/Interp` (use `ByteArray.toList` until 13.67c; the prototype states
   `SimpleStep.dquote` with `s.toList`. Better: prove `ByteArray.toList s = s.data.toList` once
   (an induction over `toList.loop`) and register it as `@[csimp]` for a project alias, so that
   specs say `s.data.toList` and compiled code runs the direct loop), `Content/Run` (`lookupBytes` without
   the copy), `Api.textString` (at the call site), `Spec/Content` (`dquote` binders),
   `Spec/RepairAgreeExt`, `Spec/RepairAgreeEncComp`.
8. Writer (files owned by 13.66 today: `Core/Write/Encrypt`, `Core/Write/Incremental`,
   `Core/Write/Annots`, `Shell/App/Save`): explicit `.toByteArray` where strings are built
   (`textBytes`, `daBytes`, `asciiStr`; 14 lines in `Write/Annots`). `bumpId` becomes
   `Md5.md5 (b ++ seed.toByteArray)`, and `Save` decodes with `String.fromUTF8? bs`. The 5
   `Write/Annots` theorems then state `.string (textBytes n).toByteArray`, with unchanged
   proofs. Schedule after 13.66 merges, or hand these files to 13.67b.
9. Shell and tests: `Shell/Views/Objects`, `Tests/ObjRender`, `Tests/Crypt`, `Tests/JPX`,
   `Tests/RasterImage`, `Tests/WriteAnnots`, `Tests/WriteIncremental`.
10. Scaling probes in `Tests/Scaling.lean`: a 64 MiB literal and hex string in a dictionary,
    bounded RSS. Add the new theorems to `scripts/axioms.lean`.

Expected proof work: about 70 new lines in `Core/Lex` (already written and green in the
prototype), 5 changed lines in existing proofs, and 4 binder type changes in existing
statements. No list reasoning has to be redone: every `List UInt8` lemma about scanners stays
valid, because the scanners are unchanged.

## Risks

* **Statement text.** `RoundTrip.lex_hex`, the `Parses` and `SimpleStep` string constructors and
  the 5 `Write/Annots` theorems change their binder type or add `.toByteArray`. They say the same
  thing, but the "statements unchanged" rule asks for a Decisions entry.
* **Hidden list conversions.** With a global coercion, statements and compiled code silently
  gain `List.toByteArray` (a copy). Do not land the prototype's `Coe`. Compiled
  `s.data.toList` costs about 32 B per byte (measured above); review every new `.data` with a
  grep.
* **Ownership.** 13.66 owns four of the files to edit (step 8).
* **What stays list-based after 13.67b**, and so costs about 25 B per byte for one huge string:
  text showing (`TextPart.str`, font decoding), `Api.textString`, the printer's `hexBytes`
  (the writer's output is a `List UInt8` throughout), and decryption until step 7's optional
  part. A 64 MiB string shown in a content stream stays at about 1.7 GB until 13.67c moves
  `TextPart.str` to `ByteArray`.
* **Trusted runtime.** `ByteArray ==` is the extern `lean_sarray_dec_eq`. The input
  `ByteArray` already trusts the same runtime.
* **Kernel evaluation.** `List.toByteArray` is a well-founded loop, so a future `decide` or `rfl`
  on a concrete string payload may not reduce in the kernel. Use `#guard`, or `simp` with
  `List.toList_data_toByteArray`.
* **Two scans per long string.** Pre-sizing reads a long string twice (`litEnd`, then
  `litStrB`). Measured +0.2 s on 64 MiB (0.52 to 0.72 s). Short strings (≤ 32 bytes, as in
  `litProbe`) could skip the scan.

## Gotchas found

* In compiled code `ByteArray.data` boxes every byte (an `Array UInt8` of 8-byte cells). So
  `s.data.toList` costs about 32 B per byte. Keep it in specs and proofs only.
* `ByteArray.emptyWithCapacity c` is definitionally `ByteArray.empty`: a capacity hint needs no
  proof.
* Building a byte array by `push` peaks at about 3 times its final size (old plus doubled new).
  Pre-size it from an allocation-free scan.
* `fun_induction` over a well-founded scanner with `let b := bytes[pos]`: close the cases with
  `simp_all +zetaDelta`. `rw [f]` rewrites the IH's occurrence first: use `conv => rhs; rw [f]`.
* A list literal `[1, 2]` does not pick up a `Coe (List UInt8) ByteArray` (it elaborates as
  `List Nat`). Write `[1, 2].toByteArray`.

## Done in 13.67b

Option 1 is implemented on the phase branch (the prototype merged and finished). Changes beyond
the prototype:

* `byteList` (`Core/Object.lean`) is the one list view of a payload: it is `a.data.toList` for
  specs and proofs, and `@[csimp] byteList_eq_impl` compiles it as a direct loop from the end
  (no boxed `Array`, no reversed copy). Every compiled consumer (`Nav`, `OptionalContent`,
  `OpenSettings`, `Attachments`, `Annot`, `CMap`, `Interp`, `Print.tokBytes`, `Api`, `Save`,
  the `objects` view, the `Repr` instances) reads payloads through it; no compiled
  `s.data.toList` is left. `SimpleStep.dquote` states its shown string as `byteList s`.
  `toByteArray_data_toList`, `data_toList_push` moved to `Core/Object.lean`.
* Decryption and encryption work on packed strings: `Crypt.decryptObj`/`decryptList`/
  `decryptDict` (and their `_depth` theorems) take `f : ByteArray → Except Error ByteArray`, and
  `Write.Encrypt.StringEnc` is `Nat → ByteArray → Except Error ByteArray`, which removes two
  list copies per string. `CSInfo.toObj` and `asciiStr` lost their list round trips.
* `Tests/Scaling.lean`: probe `long-string-payload` (a literal and a hex string of `n` bytes in a
  page dictionary and in a content stream).

Peak RSS of `inspect FILE VIEW` (binaries run directly), 64 MiB token:

| file | view | before | after |
|---|---|---|---|
| literal in page dict | `pages` / `text` / `raster` | 1,670,048 / 1,670,944 / 1,670,960 KB | 205,648 / 205,632 / 208,208 KB |
| hex in page dict | `pages` / `text` / `raster` | 884,496 / 885,040 / 890,192 KB | 205,648 / 205,776 / 208,192 KB |
| literal in content stream | `text` / `raster` | 1,757,344 / 1,771,488 KB | 1,726,816 / 1,740,624 KB (13.67c) |
| hex in content stream | `text` / `raster` | 969,584 / 983,872 KB | 906,064 / 920,128 KB (13.67c) |

Still list-based (13.67c): `TextPart.str` and font decoding, `Api.textString`, the printer's
`hexBytes`, the `objects` view's pretty-printer.

## Done in 13.67c

* **Text showing.** `TextPart.str` carries the packed operand (`ByteArray`); `Interp.lastString?`
  and `textPart?` return the payload itself. They used to build its byte list even when no
  font was set and nothing was shown. `Config.advance` takes the `ByteArray`. In `Spec/Content`,
  `SimpleStep.Tj`, `quote` and `quoteNoFont` bind `s : ByteArray` (was `List UInt8`), and
  `dquote` shows `[.str s]` (was `[.str (byteList s)]`). The meaning is unchanged: the run
  shows the operand's bytes.
* **Font decoding.** `Text.SplitKind.codesOf k a` is specified as `k.codes (byteList a)`.
  `@[csimp] codesOf_eq_impl` builds one- and two-byte codes straight from the array, from the
  end, so no byte list is made. CMap splitting still reads the byte list. `layoutParts` splits
  through `codesOf`. `strParts` keeps its type through `byteList`, so `layoutParts_codes`,
  `runGlyphs_codes` and `Api.glyph_codes` keep their statements. `advanceFn` takes the
  `ByteArray`. `@[csimp] advanceFn_eq_impl` sums one- and two-byte code advances in an index
  loop (`advOnes_eq`, `advTwos_eq`) that builds no codes.
* **`Api.textStringOf a`** is specified as `textString (byteList a)`.
  `@[csimp] textStringOf_eq_impl` tests the byte-order marks in place, then appends to one
  `String`: `utf16Go` for UTF-16BE (proved against `CMap.utf16`, `utf16Go_eq`), `String.fromUTF8?`
  of `a.extract 3 a.size`, or `pdfDocGo`. `textString` itself is unchanged (`pdfDoc` maps the
  new `pdfDocPiece`). `strOf` and `Save` use `textStringOf`.
* **Printer.** `@[csimp] tokBytes_eq_fast`: a string token is spelled by `hexTok`, in one pass
  from the end of the array (no byte list, no `flatMap`, no `++ [62]` copy). The writer's output
  is still a `List UInt8`.
* **`objects` view.** Strings are rendered from the payload onto one `String`. In the text
  form, a string of more than **65,536 bytes** (`stringShowMax`) shows its first 256 bytes
  (`stringPrefixLen`), then ` … <N bytes>`. Shorter strings print as before. The JSON form keeps
  the whole string: a line is written piece by piece (`jsonLineEmit`; strings in hex chunks of
  64 KiB), so it is never built in memory. On the 125 PDFs of `Tests/golden` and
  `Tests/adversarial`, the text and JSON outputs are byte-identical. On the 81 corpus files, JSON
  is identical, and the text differs on one line, where the threshold applies: a 153,060-byte
  `/Subject`.
* `Core/Object.lean`: `byteList_drop` and `byteList_take_succ`, the step lemmas the index loops
  are proved with.

Peak RSS of `inspect FILE VIEW` (binaries run directly), 64 MiB token:

| file | view | before (13.67b) | after |
|---|---|---|---|
| literal in content stream | `text` / `raster` | 1,726,800 / 1,740,768 KB | 270,480 / 273,552 KB |
| hex in content stream | `text` / `raster` | 906,272 / 919,904 KB | 238,224 / 240,784 KB |
| literal in page dict | `objects` | ≈ 80 B per string byte (4 MiB: 332,624 KB) | 204,960 KB |
| non-printable literal (`\x01`) in page dict | `objects` | 4 MiB: 346,704 KB | 204,944 KB |
| literal in page dict | `objects --json` | 4 MiB: 641,120 KB | 204,960 KB (4 MiB: 30,368 KB) |

What remains in the content-stream rows is not string-specific. The same file with a 64 MiB
comment in place of the string costs 204,944 KB for `text`. The string adds its payload
(1 byte per byte) on top of the copies of the content stream the page path keeps: the input,
the stream object's data, and the decoded and joined content.

A string shown with a font still costs per glyph (`Glyph` records, layout): a 1 MiB string
shown with the substitute font costs 719,184 KB for `text` before and 698,512 KB after. Glyph
output is inherent to showing the text and is not a string payload. `actualTextOf`
(`/ActualText`) and the `DisplayItem.actualTextBegin` payload are still byte lists.

## Done in 13.69

* **`/ActualText`.** `Interp.actualTextOf` returns the packed payload and
  `DisplayItem.actualTextBegin` carries it (`ByteArray`; was its byte list). Text extraction keeps
  `shownItems` as the specification (`actItem` opens a sequence with `actualChars (byteList t)`).
  `@[csimp] shownItems_eq_impl` and `shownAux_eq_impl` run `shownItemsImpl`, where an open sequence
  is a cursor over the payload (`ActCur`: PDFDocEncoding or UTF-16BE/LE by index, valid UTF-8
  through a `String.Slice`). It decodes one character when a glyph takes it
  (`ActCur.chars_next?`, `actualSrc_chars`). The characters a closing sequence leaves are decoded
  only when they are placed (`flushCur`), and they become glyphs.
* **CMap code splitting.** `Font.CMap.CMap.codesOf m a` is `m.codes (byteList a)`.
  `@[csimp] codesOf_eq_impl` runs a loop over the array with an accumulator. It reads each code
  length from at most four bytes (`CMap.codeLen_take`) and builds each code from the array
  (`sliceList_eq`, `CMap.codes_drop`). `SplitKind.codesOfImpl` uses it, and `advanceFnImpl` sums
  the CMap code advances in an index loop that builds no codes (`advCMap_eq`). Making the code
  length depend on four bytes for every CMap needs one definition change: `CsIndex.has` also
  checks that a bucket range has length `n`. For a built index this is always true, so
  `has_build` keeps its statement.
* Both old paths recursed once per element (`CMap.codes`, `CMap.utf16` under `actualChars`). At
  64 MiB the process **aborted with a stack overflow**. The loops now run in constant stack.

Peak RSS (binaries run directly). The 64 MiB `/ActualText` is inline in a `BDC` property list,
with no glyph on the page:

| input | view | before | after |
|---|---|---|---|
| literal `/ActualText` (64 MiB) | `ops` / `text` / `raster` | 1,822,304 / 4,939,824 (21.6 s) / 4,954,480 KB | 271,216 / 271,760 (0.26 s) / 273,776 KB |
| UTF-16BE hex `/ActualText` (64 MiB decoded, 128 MiB file) | `ops` / `text` | 1,986,128 KB / **abort** (stack overflow, 2,870,352 KB) | 435,072 / 434,688 KB |
| string (64 MiB) shown with an embedded two-byte CMap font | `text` | **abort** (stack overflow in the advance, 2,773,840 KB) | output-bound: ≈ 700 B per glyph (32 Mi glyphs), not run |
| same string, 1 MiB | `text` / `raster` | 336,016 / 345,728 KB | 338,288 / 360,304 KB (glyph-bound; the Identity-H twin costs 337,920 / 360,320 KB) |

At 64 MiB the CMap pieces were measured in a scratch executable (not committed) on a 64 MiB array
of `l` under the CMap `<0000> <FFFF>`. The floor (the array alone) is 79,632 KB.

| operation | before (13.67c path) | after |
|---|---|---|
| advance (`advanceFn`) | abort (stack overflow, 2,639,120 KB) | 79,696 KB (the floor, 5.2 s) |
| codes (`SplitKind.codesOf`) | abort (stack overflow, 2,638,832 KB) | 2,444,112 KB: the 32 Mi codes themselves (≈ 72 B per two-byte code) |
| advance, 4 MiB | 326,400 KB | 18,256 KB (the floor) |
| codes, 4 MiB | 325,456 KB | 165,696 KB |

The codes list is what layout reads per glyph (as 13.67c kept it). A string shown with a font
still costs about 700 bytes per glyph in glyph records. That is output, not payload.
