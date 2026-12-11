import SafePdf.Shell.Views.Common
import SafePdf.Shell.Views.Summary

/-!
# `signatures` view (task 14.12)

Plan.md §6 Phase 14, M14 (1) ("on the signed corpus every verdict agrees with `pdfsig`/OpenSSL"):
prints `SafePdf.Api.verifySignatures` for each signature field, in a stable text form (the golden
verdict files `Tests/golden/sig/*.expected`) or as JSON lines (consumed by
`scripts/corpus/signed.py`, the differential against `pdfsig` and `openssl cms -verify`).

The verdict is pure and takes the trust anchors and the time as data (`docs/signatures.md`
§Trust model, S4). The inspector takes them from the command line and the environment:

* `--anchor=FILE` (repeatable; task 14.12b, was `SAFEPDF_ANCHORS`) — certificate files, each
  DER or PEM (a PEM file may hold several `CERTIFICATE` blocks). None given: no anchors
  (every chain is "signer not trusted"). A file that cannot be read (or is larger than `Limits.maxDerBytes`) is reported on
  stderr and skipped; certificates that do not parse are dropped by the verdict itself
  (`X509.parseAll`).
* `SAFEPDF_NOW=SECONDS` — the time to judge certificate validity at, in seconds since the Unix
  epoch (may be negative). **Required** (task 14.12b): unset or not an integer, the view prints
  a message on stderr and nothing else. The effect layer has no wall-clock operation (only the
  monotonic `Op.monoNanos`), and the golden files and the differential always set it.

**Text form** (stable: no timings, no paths other than the input's): `file`, `open`, `now`,
`anchors` (the count of certificates passed), `signatures` (the count), then per signature an
indented block — field name, page (1-based), SubFilter, ByteRange `[0 a b c]` or its flaw,
coverage (`revisions k of n`, the changed objects, then any trailer changes and bytes after
the covered end), container, digest, signature, ESS, key
match, chain (status, reason, path subjects signer first), signer, the claimed signing times,
revocation, warnings, summary, headline.

**JSON form** (`--json`): one object per signature, then a final `{"path", "open", "now",
"anchors", "signatures"}` line (or `{"path", "open", "error"}` when the file does not open on
the strict path, which `verifySignatures` requires). Per signature: `index` (1-based),
`field`, `page`, `subFilter`, `byteRange` (`[0, a, b, c]` or `null`), `byteRangeFlaw`,
`coverage` (`{"covered", "sections", "changes", "trailer", "trailing"}` or `{"flaw"}`/`null`), `cms`, `digest`,
`signature`, `ess`, `keyMatch`, `chain`, `chainReason`, `signer`, `warnings`, `checksOk`
(every check below trust passed), `summary` (`validWhole`, `validChanged`, `validTrailer`,
`validUnshown`, `invalid`, `notTrusted`, `unsupported`) and `summaryText`.

**Effects** (task 14.12b, Phase 17's effect layer, Decisions 17.1): the view is an
`Effect.App` program. Each anchor file is a command-line argument (`--anchor=FILE`), so its
read grant is `Op.cliGrant FILE false`, allowed by the monitor exactly as for the input files
(`Effect.cliGrant_named`: an argument ends in `=FILE`), and it is read once by the capped
`Op.readFile` (`Limits.maxDerBytes`). `SAFEPDF_NOW` is read with `Op.getEnv` (`EnvKey.now`, a
number, never a path). Output goes to stdout/stderr only.
-/

namespace SafePdf.Shell.Views.Signatures

open SafePdf.Shell
open SafePdf.Core.Sig.Verify (SigVerdict RangeStatus CoverageStatus CmsStatus DigestStatus
  SignatureStatus KeyMatch Summary)
open SafePdf.Core.Sig.Coverage (ChangeKind)
open SafePdf.Core.Sig.X509 (ChainStatus Time)
open SafePdf.Core.Sig.Cms (EssCheck)

/-! ## Anchors from PEM or DER -/

/-- The value of one base64 character (`none` for anything else, `=` included). -/
def b64Val (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c = '+' then some 62
  else if c = '/' then some 63
  else none

/-- Decode base64 text, skipping whitespace and stopping at the first `=`; `none` on any other
character. -/
def b64Decode (s : String) : Option ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut acc := 0
  let mut bits := 0
  for c in s.toList do
    if c = '=' then break
    if c.isWhitespace then continue
    match b64Val c with
    | none => return none
    | some v =>
      acc := (acc * 64 + v) % 65536
      bits := bits + 6
      if bits ≥ 8 then
        bits := bits - 8
        out := out.push (acc / 2 ^ bits % 256).toUInt8
  return some out

#guard (b64Decode "TWFu").map (·.toList) == some [77, 97, 110]
#guard (b64Decode "TW\nE=").map (·.toList) == some [77, 97]
#guard (b64Decode "TQ==").map (·.toList) == some [77]
#guard (b64Decode "T*Q=").isNone

/-- PEM armour begin line. -/
def pemBegin : String := "-----BEGIN CERTIFICATE-----"
/-- PEM armour end line. -/
def pemEnd : String := "-----END CERTIFICATE-----"

/-- The certificates of one anchor file: every `CERTIFICATE` block of a PEM file, or the
bytes themselves (DER). -/
def certsOfFile (bytes : ByteArray) : List ByteArray :=
  match String.fromUTF8? bytes with
  | some s =>
    if (s.splitOn pemBegin).length > 1 then
      ((s.splitOn pemBegin).drop 1).filterMap fun blk =>
        match blk.splitOn pemEnd with
        | body :: _ :: _ => b64Decode body
        | _ => none
    else [bytes]
  | none => [bytes]

open SafePdf.Shell.Effect (App) in
/-- Read one anchor file: its read grant (`Op.cliGrant f false`, allowed because `f` came from a
`--anchor=f` argument), then the capped read (`Limits.maxDerBytes`). An I/O error is the outer
`.error`, a limit or read error the inner one. -/
def readAnchorFile (lim : Limits) (f : String) :
    App (Except IO.Error (Except Error ByteArray)) :=
  App.tryCatch
    (do
      let g ← App.perform (.cliGrant f false)
      let r ← App.perform (.readFile g lim.maxDerBytes .inputBytes)
      pure (.ok r))
    fun e => pure (.error e)

open SafePdf.Shell.Effect (App) in
/-- Read the anchor files given with `--anchor=FILE` (`Config.anchors`, in order); a file that
cannot be read is reported on stderr and skipped. -/
def readAnchors (cfg : Config) : App (List ByteArray) := do
  let mut out : List ByteArray := []
  for f in cfg.anchors do
    match ← readAnchorFile cfg.limits f with
    | .ok (.ok b) => out := out ++ certsOfFile b
    | .ok (.error e) => Cli.eprintln s!"inspect: anchor {f}: {renderError e}"
    | .error e => Cli.eprintln s!"inspect: anchor {f}: {e}"
  return out

open SafePdf.Shell.Effect (App) in
/-- The time from `SAFEPDF_NOW`; `none` (with a message) when it is unset or not an integer.
-/
def readNow : App (Option Time) := do
  match ← Cli.env .now with
  | some s =>
    match s.trimAscii.toString.toInt? with
    | some n => return some (Time.ofUnix n)
    | none =>
      Cli.eprintln s!"inspect: SAFEPDF_NOW='{s}' is not a number of seconds"
      return none
  | none =>
    Cli.eprintln "inspect: SAFEPDF_NOW is not set (the signatures view needs the time, in seconds since the Unix epoch)"
    return none

/-! ## Rendering the verdict parts -/

/-- `added`, `changed`, `freed`. -/
def changeText : ChangeKind → String
  | .added => "added"
  | .changed => "changed"
  | .freed => "freed"

/-- The ByteRange line. -/
def rangeText : RangeStatus → String
  | .ok a b c => s!"ok [0 {a} {b} {c}]"
  | .bad f => s!"bad ({f.tag})"

/-- The changes after signing, `3 changed, 8 added` (or `none`). -/
def changesText (ch : List (Nat × ChangeKind)) : String :=
  if ch.isEmpty then "none" else ", ".intercalate (ch.map fun (n, k) => s!"{n} {changeText k}")

/-- The coverage line. -/
def coverageText : CoverageStatus → String
  | .ok k n ch => s!"revisions {k} of {n}; changed after signing: {changesText ch}"
  | .bad f => s!"bad ({f.tag})"
  | .notChecked => "not checked"

/-- The trailer changes and the bytes after the covered prefix that no displayed revision
accounts for (tasks 14.19, 14.20; the bytes only when every section is covered — otherwise
later revisions follow the prefix), appended to the coverage line when there are any:
`; trailer /Root: 1 0 R → 11 0 R`, `; 215 bytes after the covered end not displayed`. -/
def extrasText (v : SigVerdict) : String :=
  let unshown := match v.coverage with
    | .ok k n _ => k == n && v.trailing != 0
    | _ => false
  String.join (v.trailerChanges.map fun c => s!"; {c.text}") ++
    (if unshown then s!"; {v.trailing} bytes after the covered end not displayed" else "")

/-- The container line. -/
def cmsText : CmsStatus → String
  | .ok => "ok"
  | .invalid w => s!"invalid: {w}"
  | .unsupported w => s!"unsupported: {w}"
  | .notChecked => "not checked"

/-- The digest line. -/
def digestText : DigestStatus → String
  | .ok => "ok"
  | .inSignature => "in signature (no signed attributes)"
  | .mismatch => "mismatch"
  | .unsupported w => s!"unsupported: {w}"
  | .notChecked => "not checked"

/-- The signature line. -/
def signatureText : SignatureStatus → String
  | .ok => "ok"
  | .invalid w => s!"invalid: {w}"
  | .unsupported w => s!"unsupported: {w}"
  | .notChecked => "not checked"

/-- The ESS line. -/
def essText : EssCheck → String
  | .absent => "absent"
  | .ok => "ok"
  | .mismatch w => s!"mismatch: {w}"
  | .unsupported w => s!"unsupported: {w}"

/-- The key-match line. -/
def keyText : KeyMatch → String
  | .same => "same"
  | .different => "different"
  | .unknown w => s!"unknown: {w}"

/-- A chain status word. -/
def chainStatusText : ChainStatus → String
  | .trusted => "trusted"
  | .untrusted => "untrusted"
  | .expired => "expired"
  | .incomplete => "incomplete"
  | .unsupported => "unsupported"

/-- The summary's constructor name (JSON). -/
def summaryKind : Summary → String
  | .validWhole => "validWhole"
  | .validChanged _ => "validChanged"
  | .validTrailer _ _ => "validTrailer"
  | .validUnshown _ => "validUnshown"
  | .invalid _ => "invalid"
  | .notTrusted _ _ => "notTrusted"
  | .unsupported _ => "unsupported"

/-- An optional string, `-` when absent. -/
def optText : Option String → String
  | some s => s
  | none => "-"

/-- The field name. -/
def fieldOf (v : SigVerdict) : Option String := SafePdf.Api.SigVerdict.fieldText v

/-- The claimed signing time from the signed attributes. -/
def signingTimeOf (v : SigVerdict) : Option String := v.signingTime.map (·.text)

/-- The dictionary's `/M` (bytes as Latin-1). -/
def dictTimeOf (v : SigVerdict) : Option String :=
  v.dictTime.map fun b => String.ofList (b.toList.map fun x => Char.ofNat x.toNat)

/-- The chain path's subjects, signer first. -/
def pathOf (v : SigVerdict) : List String :=
  match v.chain with
  | some c => c.path.map (·.subject.render)
  | none => []

/-- The text block of one signature (index 1-based). -/
def verdictLines (k : Nat) (v : SigVerdict) : List String :=
  let chain := match v.chain with
    | some c => s!"{chainStatusText c.status} ({Core.Sig.Verify.reasonText c.reason})"
    | none => "none"
  let page := match v.page with
    | some p => toString (p + 1)
    | none => "-"
  [ s!"signature {k}:"
  , s!"  field:        {optText (fieldOf v)}"
  , s!"  page:         {page}"
  , s!"  subfilter:    {optText v.subFilter}"
  , s!"  byterange:    {rangeText v.byteRange}"
  , s!"  coverage:     {coverageText v.coverage}{extrasText v}"
  , s!"  container:    {cmsText v.cms}"
  , s!"  digest:       {digestText v.digest}"
  , s!"  signature:    {signatureText v.signature}"
  , s!"  ess:          {essText v.ess}"
  , s!"  key:          {keyText v.keyMatch}"
  , s!"  chain:        {chain}" ] ++
  (pathOf v).map (fun s => s!"    path:       {s}") ++
  [ s!"  signer:       {optText v.signer}"
  , s!"  signing time: {optText (signingTimeOf v)} (claimed, unverified)"
  , s!"  /M:           {optText (dictTimeOf v)} (claimed, unverified)"
  , s!"  revocation:   not checked" ] ++
  (if v.warnings.isEmpty then ["  warnings:     none"]
   else v.warnings.map fun w => s!"  warning:      {w.text}") ++
  [ s!"  summary:      {v.summary.text}"
  , s!"  headline:     {v.headline}" ]

/-- A JSON string or `null`. -/
def jsonOpt : Option String → String
  | some s => jsonString s
  | none => "null"

/-- The JSON line of one signature (index 1-based). -/
def verdictJson (path : String) (k : Nat) (v : SigVerdict) : String :=
  let br := match v.byteRange with
    | .ok a b c => s!"[0, {a}, {b}, {c}]"
    | .bad _ => "null"
  let flaw := match v.byteRange with
    | .bad f => jsonString f.tag
    | .ok .. => "null"
  let cov := match v.coverage with
    | .ok k n ch => jsonObject [("covered", toString k), ("sections", toString n),
        ("changes", toString ch.length),
        ("trailer", "[" ++ ", ".intercalate (v.trailerChanges.map (jsonString ·.text)) ++ "]"),
        ("trailing", toString v.trailing)]
    | .bad f => jsonObject [("flaw", jsonString f.tag)]
    | .notChecked => "null"
  let (chain, reason) := match v.chain with
    | some c => (jsonString (chainStatusText c.status),
        jsonString (Core.Sig.Verify.reasonText c.reason))
    | none => ("null", "null")
  jsonObject
    [ ("path", jsonString path), ("index", toString k), ("field", jsonOpt (fieldOf v)),
      ("page", match v.page with | some p => toString p | none => "null"),
      ("subFilter", jsonOpt v.subFilter), ("byteRange", br), ("byteRangeFlaw", flaw),
      ("coverage", cov), ("cms", jsonString (cmsText v.cms)),
      ("digest", jsonString (digestText v.digest)),
      ("signature", jsonString (signatureText v.signature)),
      ("ess", jsonString (essText v.ess)), ("keyMatch", jsonString (keyText v.keyMatch)),
      ("chain", chain), ("chainReason", reason), ("signer", jsonOpt v.signer),
      ("warnings", "[" ++ ", ".intercalate (v.warnings.map (jsonString ·.text)) ++ "]"),
      ("checksOk", if v.checksOk then "true" else "false"),
      ("summary", jsonString (summaryKind v.summary)),
      ("summaryText", jsonString v.summary.text) ]

/-- The `signatures` view. -/
def view : View where
  name := "signatures"
  description := "signature verdicts per field (--anchor=cert DER/PEM trust anchor, repeatable; SAFEPDF_NOW=unix seconds, required)"
  run cfg i := do
    let some now ← readNow | return
    let anchors ← readAnchors cfg
    let opened := Summary.openMode i.result
    match Core.Sig.Verify.verifySignatures cfg.limits i.bytes anchors now with
    | .error e =>
      if cfg.json then
        Cli.println (jsonObject [ ("path", jsonString i.path), ("open", jsonString opened),
          ("error", jsonString (renderError e)) ])
      else
        Cli.println s!"file:       {i.path}\nopen:       {opened}\nerror:      {renderError e}"
    | .ok vs =>
      let idx := (List.range vs.length).map (· + 1)
      if cfg.json then
        for (k, v) in idx.zip vs do
          Cli.println (verdictJson i.path k v)
        Cli.println (jsonObject [ ("path", jsonString i.path), ("open", jsonString opened),
          ("now", toString now.unix), ("anchors", toString anchors.length),
          ("signatures", toString vs.length) ])
      else
        let head := [ s!"file:       {i.path}", s!"open:       {opened}",
          s!"now:        {now.render}", s!"anchors:    {anchors.length}",
          s!"signatures: {vs.length}" ]
        let body := (idx.zip vs).flatMap fun (k, v) => verdictLines k v
        Cli.println ("\n".intercalate (head ++ body))

end SafePdf.Shell.Views.Signatures
