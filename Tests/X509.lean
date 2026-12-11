import SafePdf.Core.Sig.X509

/-!
# X.509 parsing and chain building (task 14.5; Plan.md §6 Phase 14)

Fixtures in `Tests/fixtures-x509/`, made by `generate.sh` there (OpenSSL 3.5, throwaway keys,
only the DER certificates kept): an RSA root (2020–2040), an intermediate with `pathlen:0`
(2022–2035) and a leaf (2024–2030, digitalSignature + nonRepudiation, EKU emailProtection),
plus variants. `now` is chosen against those periods.

* **parsing**: every fixture parses; fields of the root and the leaf (version, names and their
  rendering with an escaped comma, validity, RSA key size and exponent, basicConstraints,
  keyUsage bits, EKU, the raw TBSCertificate is the certificate's first element); the
  RSASSA-PSS parameters; EC keys on P-256 and P-384 (the parsed point satisfies the curve
  equation) and the ECDSA signature algorithms;
* **chains** (anchors = the root unless said): good chain (also with the bag in another
  order, a PSS leaf and a P-256 leaf issued by the RSA intermediate), expired leaf,
  not-yet-valid leaf, missing intermediate, wrong issuer, bad signature, intermediate without
  the CA flag, pathLen exceeded, missing keyCertSign, unknown critical extension, self-signed
  leaf not in the anchors (and in them), chain longer than the limit (and exactly at it),
  signer EKU and keyUsage refused, a chain ending at a root that is not an anchor, the issuer
  priority (a non-CA twin of the intermediate in the bag is passed over), ECDSA links
  through `Core.Crypt.Ecdsa` (a P-256 leaf under a P-384 root: trusted, bad signature, wrong
  anchor; the self-signed P-384 root), a signer that does not parse;
* **mutations**: no single-bit flip anywhere in the RSA leaf or the ECDSA leaf yields a
  trusted chain.
-/

namespace SafePdf.Tests.X509

open SafePdf
open SafePdf.Core.Sig.X509

/-- Report a failed check. -/
def check (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"x509: FAILED {name}"
  return 1

/-- The fixture directory. -/
def dir : System.FilePath := "Tests" / "fixtures-x509"

/-- The default limits. -/
def lim : Limits := {}

/-- January 1st of year `y`, 00:00:00Z. -/
def jan1 (y : Nat) : Time := (Time.ofFields? y 1 1 0 0 0).getD default

/-- A chain result in short form: status, reason, path length. -/
def summary (r : ChainResult) : ChainStatus × Reason × Nat := (r.status, r.reason, r.path.length)

/-- The P-256 field prime. -/
def p256 : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
/-- The P-256 curve coefficient `b`. -/
def b256 : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
/-- The P-384 field prime. -/
def p384 : Nat := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1
/-- The P-384 curve coefficient `b`. -/
def b384 : Nat :=
  0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef

/-- Whether `(x, y)` is on the curve `y² = x³ − 3x + b` over `F_p`. -/
def onCurve (p b x y : Nat) : Bool := x < p && y < p && (y * y) % p == (x ^ 3 + 3 * (p - 1) * x + b) % p

/-- Whether a key is an EC key on the given curve whose point is on it. -/
def ecOk (k : PublicKey) (c : Curve) : Bool :=
  match k with
  | .ec c' q => c' == c &&
    (match c with | .p256 => onCurve p256 b256 q.x q.y | .p384 => onCurve p384 b384 q.x q.y)
  | _ => false

/-! ## Adversarial bags, keys and INTEGERs (task 14.17) -/

/-- Milliseconds since an earlier `IO.monoNanosNow`. -/
def msSince (t0 : Nat) : IO Nat := return ((← IO.monoNanosNow) - t0) / 1000000

/-- Deterministic pseudo-random bytes (a 64-bit LCG, high byte). -/
def prng (seed n : Nat) : ByteArray := Id.run do
  let mut s := seed
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    out := out.push (s >>> 56).toUInt8
  return out

/-- `a⁻¹ mod m` by the extended Euclidean algorithm (`a` and `m` coprime). -/
def modInv (a m : Nat) : Nat := Id.run do
  let mut r0 : Int := m
  let mut r1 : Int := a
  let mut t0 : Int := 0
  let mut t1 : Int := 1
  for _ in [0:4 * m.log2 + 8] do
    if r1 != 0 then
      let q := r0 / r1
      (r0, r1) := (r1, r0 - q * r1)
      (t0, t1) := (t1, t0 - q * t1)
  return (t0 % (m : Int)).toNat

/-- Mersenne-prime exponents whose primes multiply to a 16,344-bit squarefree modulus (close
to `Rsa.maxModulusBits`): a key we can sign with, no prime search needed. -/
def mersenneExps : List Nat := [11213, 4253, 521, 127, 89, 61, 31, 19, 17, 13]

/-- A name `X` as raw bytes (chain building compares names byte for byte). -/
def nameX : Name := ⟨"X".toUTF8, []⟩

/-- A synthetic CA certificate named `X` (issuer and subject), valid 1970–2033, with `key`;
`der` distinguishes it, `tbs`/`sig` are what its issuer signed. -/
def synthCa (i : Nat) (key : PublicKey) (tbs sig : ByteArray) : Cert :=
  { der := prng (7000 + i) 32, tbs, version := 2, serial := i, sigAlg := .rsaPkcs1 .sha256,
    issuer := nameX, subject := nameX, notBefore := ⟨0⟩, notAfter := ⟨2000000000⟩, key,
    exts := { basic := some ⟨true, none⟩ }, sigValue := sig }

/-- DER length octets. -/
def derLen (n : Nat) : ByteArray :=
  if n < 128 then ⟨#[n.toUInt8]⟩
  else
    let k := (n.log2 + 8) / 8
    ⟨#[(0x80 + k).toUInt8] ++ (List.range k).reverse.toArray.map fun i => (n >>> (8 * i)).toUInt8⟩

/-- One DER value. -/
def tlv (tag : UInt8) (content : ByteArray) : ByteArray :=
  ⟨#[tag]⟩ ++ derLen content.size ++ content

/-- The concatenation of byte strings. -/
def cat (xs : List ByteArray) : ByteArray := xs.foldl (· ++ ·) .empty

/-- Bytes from a list. -/
def bl (l : List Nat) : ByteArray := ⟨(l.map (·.toUInt8)).toArray⟩

/-- `sha256WithRSAEncryption` as an AlgorithmIdentifier. -/
def sha256RsaAlg : ByteArray :=
  tlv 0x30 (cat [tlv 0x06 (bl [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 11]), tlv 0x05 .empty])

/-- A minimal v3 certificate with the given field contents (`exts`: raw extensions; `alg`: the
signature AlgorithmIdentifier, used in both places). Its signature is not valid. -/
def mkCertDer (version serial modulus exponent : ByteArray) (exts : List ByteArray)
    (alg : ByteArray := sha256RsaAlg) : ByteArray :=
  let name := tlv 0x30 (tlv 0x31 (tlv 0x30 (cat [tlv 0x06 (bl [0x55, 4, 3]), tlv 0x0c "X".toUTF8])))
  let validity := tlv 0x30 (cat [tlv 0x17 "200101000000Z".toUTF8, tlv 0x17 "400101000000Z".toUTF8])
  let rsaAlg := tlv 0x30 (cat [tlv 0x06 (bl [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 1]),
    tlv 0x05 .empty])
  let rsaKey := tlv 0x30 (cat [tlv 0x02 modulus, tlv 0x02 exponent])
  let spki := tlv 0x30 (cat [rsaAlg, tlv 0x03 (bl [0] ++ rsaKey)])
  let extsBlk := if exts.isEmpty then .empty else tlv 0xA3 (tlv 0x30 (cat exts))
  let tbs := tlv 0x30 (cat [tlv 0xA0 (tlv 0x02 version), tlv 0x02 serial, alg, name, validity,
    name, spki, extsBlk])
  tlv 0x30 (cat [tbs, alg, tlv 0x03 (bl [0] ++ prng 5 256)])

/-- A basicConstraints extension (CA) with the given pathLenConstraint content. -/
def basicExt (pathLen : ByteArray) : ByteArray :=
  tlv 0x30 (cat [tlv 0x06 (bl [0x55, 0x1d, 0x13]), tlv 0x01 (bl [0xff]),
    tlv 0x04 (tlv 0x30 (cat [tlv 0x01 (bl [0xff]), tlv 0x02 pathLen]))])

/-- A non-critical extension with the given OID content. -/
def oidExt (oid : ByteArray) : ByteArray :=
  tlv 0x30 (cat [tlv 0x06 oid, tlv 0x04 (tlv 0x05 .empty)])

/-- The adversarial cases of task 14.17: hostile certificate bags (count, keys) and long
INTEGERs/OIDs in certificates, each within a tight time budget. -/
def adversarial : IO Nat := do
  let mut f := 0
  let now : Time := ⟨1800000000⟩
  -- The signer's issuer is `X`; every hostile certificate is a valid CA named `X`.
  let signerOf (tbs sig : ByteArray) : Cert :=
    { synthCa 0 (.rsa 7 3) tbs sig with subject := ⟨"leaf".toUTF8, []⟩, exts := {} }
  let sig16k := (prng 3 2048).set! 0 0x01
  let hostileFull (i : Nat) : Cert :=
    let n := Core.Crypt.Rsa.os2ip (prng (1000 + i) 2048) ||| 2 ^ 16383 ||| 1
    synthCa (100 + i) (.rsa n (n - 2)) .empty .empty
  -- (1) 256 certificates with 16384-bit keys and full-size exponents: 0.58 s each before
  -- (about 150 s for the bag); now the bag is over `maxCertBag` and is not searched.
  let bag256 := (List.range 256).map hostileFull
  f := f + (← check "hostile 16384-bit keys with full-size exponents"
    (bag256.all fun c => match c.key with
      | .rsa n e => n.log2 == 16383 && e.log2 == 16383 | _ => false))
  let t0 ← IO.monoNanosNow
  let r1 := summary (buildChain lim [] bag256 now (signerOf (prng 2 300) sig16k))
  let ms1 ← msSince t0
  f := f + (← check s!"256-certificate bag refused ({ms1} ms)"
    (r1 == (.unsupported, .tooManyCertificates 256 32, 1) && ms1 < 1000))
  -- (2) the same keys, 32 of them (at the cap): every exponent is over 64 bits, refused
  -- before any modular exponentiation.
  let t0 ← IO.monoNanosNow
  let r2 := summary (buildChain lim [] (bag256.take 32) now (signerOf (prng 2 300) sig16k))
  let ms2 ← msSince t0
  f := f + (← check s!"32 full-exponent keys: unsupported ({ms2} ms)"
    (r2 == (.unsupported, .unsupportedAlgorithm 0, 1) && ms2 < 1000))
  -- (3) the worst accepted case: a chain to the depth limit through a full bag, every step
  -- trying all hostile certificates (16344-bit keys, 64-bit exponents) before the genuine
  -- issuer; the tenth step finds only hostile candidates and ends at the self-signed ninth
  -- genuine certificate. The genuine key is a product of Mersenne primes; all genuine certificates share
  -- one TBS, so one signature serves every link.
  let primes := mersenneExps.map (2 ^ · - 1)
  let nG := primes.foldl (· * ·) 1
  let eG := 65537
  let dG := modInv eG (primes.foldl (fun a p => a * (p - 1)) 1)
  let k := Core.Crypt.Rsa.byteLen nG
  let tbsG := prng 11 600
  let sigG := match Core.Crypt.Rsa.emsaPkcs1v15Encode .sha256 (Core.Crypt.Sha2.sha256 tbsG) k with
    | some em =>
      (Core.Crypt.Rsa.i2osp (Core.Crypt.Rsa.powMod (Core.Crypt.Rsa.os2ip em) dG nG) k).getD .empty
    | none => .empty
  let genuine := (List.range 9).map fun i => synthCa (200 + i) (.rsa nG eG) tbsG sigG
  let hostile64 := (List.range 23).map fun i =>
    let n := 2 ^ (8 * k) - 1 - 2 * Core.Crypt.Rsa.os2ip (prng (3000 + i) 16)
    let e := Core.Crypt.Rsa.os2ip (prng (4000 + i) 8) ||| 2 ^ 63 ||| 1
    synthCa (300 + i) (.rsa n e) tbsG sigG
  f := f + (← check "genuine Mersenne key verifies"
    (verifiedBy (signerOf tbsG sigG) (genuine.headD default) == .ok && nG.log2 + 1 == 16344))
  f := f + (← check "hostile 16344-bit keys with 64-bit exponents"
    (hostile64.all fun c => match c.key with
      | .rsa n e => n.log2 + 1 == 16344 && e.log2 == 63 | _ => false))
  let t0 ← IO.monoNanosNow
  let r3 := buildChain lim [] (hostile64 ++ genuine) now (signerOf tbsG sigG)
  let ms3 ← msSince t0
  f := f + (← check s!"worst accepted bag: 10 steps ({ms3} ms, \
      {repr r3.status} {repr r3.reason} {r3.path.length})"
    ((r3.status, r3.reason, r3.path.length) == (.untrusted, .selfSignedNotAnchor 9, 10) &&
      ms3 < 2000))
  -- (4) a 1 MiB TBSCertificate checked against a full bag: hashed once per candidate list
  let bigTbs := prng 12 (1 <<< 20)
  let t0 ← IO.monoNanosNow
  let r4 := summary (buildChain lim [] (hostile64 ++ genuine) now (signerOf bigTbs sigG))
  let ms4 ← msSince t0
  f := f + (← check s!"1 MiB TBS against 32 candidates ({ms4} ms, {repr r4})"
    (r4 == (.untrusted, .badSignature 0, 1) && ms4 < 2000))
  IO.println s!"  x509: hostile bags: 256 refused {ms1} ms, 32 full-exponent keys {ms2} ms, \
    worst accepted chain (10 steps x 23 hostile 16344-bit checks) {ms3} ms, 1 MiB TBS {ms4} ms"
  -- Long INTEGERs and OIDs: `Der.Node.natVal` is quadratic (1 MiB: about 73 s), so every
  -- caller checks the length first.
  let mib := 1 <<< 20
  let big := bl [0x7f] ++ prng 21 (mib - 1)
  let modulus := bl [0x00, 0xc1] ++ prng 22 254
  let e65537 := bl [1, 0, 1]
  let v3 := bl [2]
  let parse (b : ByteArray) := parseCert lim b
  let t0 ← IO.monoNanosNow
  f := f + (← check "baseline synthetic certificate parses"
    ((parse (mkCertDer v3 (bl [1]) modulus e65537 [])).toOption.isSome))
  f := f + (← check "1 MiB serial: malformed"
    (match parse (mkCertDer v3 big modulus e65537 []) with
      | .error (.malformed "serialNumber") => true | _ => false))
  f := f + (← check "64-byte serial accepted, 65-byte refused"
    ((parse (mkCertDer v3 (bl [0x7f] ++ prng 23 63) modulus e65537 [])).toOption.isSome &&
     (parse (mkCertDer v3 (bl [0x7f] ++ prng 23 64) modulus e65537 [])).toOption.isNone))
  f := f + (← check "1 MiB modulus: key unsupported"
    (match parse (mkCertDer v3 (bl [1]) big e65537 []) with
      | .ok c => c.key == .other [1, 2, 840, 113549, 1, 1, 1] | _ => false))
  f := f + (← check "1 MiB exponent: key unsupported"
    (match parse (mkCertDer v3 (bl [1]) modulus big []) with
      | .ok c => c.key == .other [1, 2, 840, 113549, 1, 1, 1] | _ => false))
  f := f + (← check "65-bit exponent: parsed, its links unsupported"
    (match parse (mkCertDer v3 (bl [1]) modulus (bl [1, 0, 0, 0, 0, 0, 0, 0, 1]) []) with
      | .ok c => (match c.key with | .rsa _ e => e == 2 ^ 64 + 1 | _ => false) &&
          verifiedBy c c == .unsupported
      | _ => false))
  f := f + (← check "1 MiB version: badVersion"
    (match parse (mkCertDer big (bl [1]) modulus e65537 []) with
      | .error .badVersion => true | _ => false))
  f := f + (← check "1 MiB pathLenConstraint: malformed"
    (match parse (mkCertDer v3 (bl [1]) modulus e65537 [basicExt big]) with
      | .error (.malformed "pathLenConstraint") => true | _ => false))
  f := f + (← check "8-byte pathLenConstraint accepted, 9-byte refused"
    ((match parse (mkCertDer v3 (bl [1]) modulus e65537
        [basicExt (bl [0x7f, 1, 2, 3, 4, 5, 6, 7])]) with
      | .ok c => c.exts.basic == some ⟨true, some 0x7f01020304050607⟩ | _ => false) &&
     (parse (mkCertDer v3 (bl [1]) modulus e65537
        [basicExt (bl [0x7f, 1, 2, 3, 4, 5, 6, 7, 8])])).toOption.isNone))
  let longArc := bl [0x2a] ++ ⟨Array.replicate (mib - 2) 0x81⟩ ++ bl [0x01]
  f := f + (← check "1 MiB OID arc in an extension: malformed"
    (match parse (mkCertDer v3 (bl [1]) modulus e65537 [oidExt longArc]) with
      | .error (.malformed _) => true | _ => false))
  f := f + (← check "586-byte OID accepted"
    ((parse (mkCertDer v3 (bl [1]) modulus e65537
      [oidExt (bl [0x2a] ++ ⟨Array.replicate 584 0x81⟩ ++ bl [0x01])])).toOption.isSome))
  let pssAlg (salt : ByteArray) := tlv 0x30 (cat [tlv 0x06 (bl [0x2a, 0x86, 0x48, 0x86, 0xf7,
    0x0d, 1, 1, 10]), tlv 0x30 (tlv 0xA2 (tlv 0x02 salt))])
  f := f + (← check "PSS salt 32 parses"
    (match parse (mkCertDer v3 (bl [1]) modulus e65537 [] (alg := pssAlg (bl [32]))) with
      | .ok c => c.sigAlg == .rsaPss .sha1 .sha1 32 | _ => false))
  f := f + (← check "1 MiB PSS salt length: malformed"
    (match parse (mkCertDer v3 (bl [1]) modulus e65537 [] (alg := pssAlg big)) with
      | .error (.malformed "saltLength") => true | _ => false))
  let msInts ← msSince t0
  f := f + (← check s!"long INTEGER/OID cases within 2 s ({msInts} ms)" (msInts < 2000))
  IO.println s!"  x509: 1 MiB serial/modulus/exponent/version/pathLen/OID/salt cases {msInts} ms"
  return f

/-- The suite. -/
def run : IO Nat := do
  let mut f := 0
  let names := ["root", "inter", "leaf", "leaf-pss", "leaf-wrongissuer", "inter-noca",
    "inter-nokcs", "inter2", "leaf3", "leaf-crit", "leaf-server", "leaf-keyenc", "self",
    "ec-leaf", "ec-root", "ec-leaf2"]
  let mut certs : List (String × Cert) := []
  for n in names do
    let b ← IO.FS.readBinFile (dir / s!"{n}.der")
    match parseCert lim b with
    | .ok c => certs := certs ++ [(n, c)]
    | .error e =>
      f := f + (← check s!"parse {n}: {repr e}" false)
  if f > 0 then return f
  let get (n : String) : Cert := ((certs.find? (·.1 == n)).map (·.2)).getD default
  let root := get "root"
  let inter := get "inter"
  let leaf := get "leaf"
  -- parsing: fields
  f := f + (← check "root version" (root.version == 2))
  f := f + (← check "root subject render"
    (root.subject.render == "CN=Test Root CA, O=safe-pdf test, C=XX"))
  f := f + (← check "root self-issued" root.selfIssued)
  f := f + (← check "root basicConstraints"
    (root.exts.basic == some ⟨true, none⟩))
  f := f + (← check "root keyUsage keyCertSign+cRLSign" (root.exts.keyUsage == some 0x60))
  f := f + (← check "root validity"
    (root.notBefore.render == "2020-01-01 00:00:00Z" && root.notAfter == jan1 2040))
  f := f + (← check "root key" (match root.key with
    | .rsa n e => e == 65537 && n.log2 + 1 == 2048 | _ => false))
  f := f + (← check "root alg" (root.sigAlg == .rsaPkcs1 .sha256))
  f := f + (← check "inter pathLen 0" (inter.exts.basic == some ⟨true, some 0⟩))
  f := f + (← check "leaf subject render (escaped comma)"
    (leaf.subject.render == "CN=Jane Doe\\, Signer, O=safe-pdf test, C=XX"))
  f := f + (← check "leaf issuer = inter subject (bytes)"
    (bytesEq leaf.issuer.raw inter.subject.raw && !leaf.selfIssued))
  f := f + (← check "leaf CN" (leaf.subject.commonName? == some "Jane Doe\\, Signer"))
  f := f + (← check "leaf keyUsage digitalSignature+nonRepudiation"
    (leaf.exts.keyUsage == some 3))
  f := f + (← check "leaf EKU" (leaf.exts.eku == some [[1, 3, 6, 1, 5, 5, 7, 3, 4]]))
  f := f + (← check "leaf basicConstraints" (leaf.exts.basic == some ⟨false, none⟩))
  f := f + (← check "leaf validity" (leaf.notBefore == jan1 2024 && leaf.notAfter == jan1 2030))
  f := f + (← check "leaf extensions listed"
    (leaf.exts.all.map (·.critical) == [false, true, false, false, false] &&
     leaf.exts.unknownCritical.isEmpty))
  f := f + (← check "leaf serial positive" (0 < leaf.serial))
  f := f + (← check "leaf TBS is the first element"
    (bytesEq leaf.tbs (leaf.der.extract 4 (4 + leaf.tbs.size)) && leaf.tbs.get! 0 == 0x30))
  f := f + (← check "leaf signature length" (leaf.sigValue.size == 256))
  f := f + (← check "PSS params" ((get "leaf-pss").sigAlg == .rsaPss .sha256 .sha256 32))
  f := f + (← check "leaf-crit unknown critical"
    ((get "leaf-crit").exts.unknownCritical == [[1, 3, 6, 1, 4, 1, 55555, 1]]))
  f := f + (← check "EC P-256 key on curve" (ecOk (get "ec-leaf").key .p256))
  f := f + (← check "EC P-384 key on curve" (ecOk (get "ec-root").key .p384))
  f := f + (← check "EC root alg" ((get "ec-root").sigAlg == .ecdsa .sha384))
  f := f + (← check "EC leaf2 alg" ((get "ec-leaf2").sigAlg == .ecdsa .sha256))
  f := f + (← check "EC leaf issued by RSA" ((get "ec-leaf").sigAlg == .rsaPkcs1 .sha256))
  -- parse failures
  let leafDer := leaf.der
  f := f + (← check "truncated leaf rejected"
    ((parseCert lim (leafDer.extract 0 (leafDer.size - 1))).toOption.isNone))
  f := f + (← check "trailing byte rejected" ((parseCert lim (leafDer.push 0)).toOption.isNone))
  -- chains
  let now := jan1 2028
  let anchors := [root]
  let chain (s : Cert) (bag : List Cert) (now : Time := now) (anchors := anchors)
      (lim := lim) := summary (buildChain lim anchors bag now s)
  f := f + (← check "good chain" (chain leaf [leaf, inter, root] == (.trusted, .ok, 3)))
  f := f + (← check "good chain, bag reordered" (chain leaf [root, inter] == (.trusted, .ok, 3)))
  f := f + (← check "good chain path order"
    ((buildChain lim anchors [inter] now leaf).path.map (·.subject.commonName?) ==
      [some "Jane Doe\\, Signer", some "Test Intermediate CA", some "Test Root CA"]))
  f := f + (← check "PSS leaf" (chain (get "leaf-pss") [inter] == (.trusted, .ok, 3)))
  f := f + (← check "EC leaf under RSA CA" (chain (get "ec-leaf") [inter] == (.trusted, .ok, 3)))
  f := f + (← check "expired leaf" (chain leaf [inter] (now := jan1 2031) ==
    (.expired, .expiredAt 0, 3)))
  f := f + (← check "not yet valid leaf" (chain leaf [inter] (now := jan1 2023) ==
    (.expired, .notYetValid 0, 3)))
  f := f + (← check "validity bounds inclusive" (chain leaf [inter] (now := jan1 2030) ==
    (.trusted, .ok, 3) && chain leaf [inter] (now := ⟨(jan1 2030).unix + 1⟩) ==
    (.expired, .expiredAt 0, 3)))
  f := f + (← check "missing intermediate" (chain leaf [leaf] == (.incomplete, .issuerNotFound 0, 1)))
  f := f + (← check "wrong issuer" (chain (get "leaf-wrongissuer") [inter] ==
    (.untrusted, .badSignature 0, 1)))
  let badSig := leafDer.set! (leafDer.size - 1) (leafDer.get! (leafDer.size - 1) ^^^ 1)
  match parseCert lim badSig with
  | .ok c => f := f + (← check "bad signature" (chain c [inter] == (.untrusted, .badSignature 0, 1)))
  | .error _ => f := f + (← check "bad signature parses" false)
  f := f + (← check "intermediate without CA flag" (chain leaf [get "inter-noca"] ==
    (.untrusted, .notCA 1, 3)))
  f := f + (← check "issuer priority: CA twin preferred" (chain leaf [get "inter-noca", inter] ==
    (.trusted, .ok, 3)))
  f := f + (← check "pathLen exceeded" (chain (get "leaf3") [get "inter2", inter] ==
    (.untrusted, .pathLenExceeded 2 0, 4)))
  f := f + (← check "missing keyCertSign" (chain leaf [get "inter-nokcs"] ==
    (.untrusted, .noKeyCertSign 1, 3)))
  f := f + (← check "unknown critical extension" (chain (get "leaf-crit") [inter] ==
    (.unsupported, .unknownCriticalExtension 0 [1, 3, 6, 1, 4, 1, 55555, 1], 3)))
  f := f + (← check "self-signed leaf not in anchors" (chain (get "self") [get "self"] ==
    (.untrusted, .selfSignedNotAnchor 0, 1)))
  f := f + (← check "self-signed leaf in anchors" (chain (get "self") []
    (anchors := [root, get "self"]) == (.trusted, .ok, 1)))
  f := f + (← check "chain longer than the limit" (chain leaf [inter] (lim := { maxCertChain := 2 }) ==
    (.unsupported, .chainTooLong 2, 2)))
  f := f + (← check "chain at the limit" (chain leaf [inter] (lim := { maxCertChain := 3 }) ==
    (.trusted, .ok, 3)))
  f := f + (← check "signer EKU refused" (chain (get "leaf-server") [inter] ==
    (.untrusted, .signerEku, 3)))
  f := f + (← check "signer keyUsage refused" (chain (get "leaf-keyenc") [inter] ==
    (.untrusted, .signerKeyUsage, 3)))
  f := f + (← check "root not an anchor" (chain leaf [inter, root] (anchors := [get "ec-root"]) ==
    (.untrusted, .selfSignedNotAnchor 2, 3)))
  f := f + (← check "no anchors" (chain leaf [inter] (anchors := []) ==
    (.incomplete, .issuerNotFound 1, 2)))
  -- ECDSA links (task 14.4's verifier): P-256 leaf under a P-384 root, SHA-256 and SHA-384
  let ecLeaf := get "ec-leaf2"
  let ecRoot := get "ec-root"
  f := f + (← check "ECDSA chain (P-384 issuer, SHA-256)"
    (chain ecLeaf [] (anchors := [ecRoot]) == (.trusted, .ok, 2)))
  f := f + (← check "ECDSA P-384 self-signature (SHA-384)" (verifiedBy ecRoot ecRoot == .ok))
  -- as a signer the root fails the signer keyUsage check first (it has only keyCertSign)
  f := f + (← check "EC root as signer" (chain ecRoot [] == (.untrusted, .signerKeyUsage, 1)))
  f := f + (← check "ECDSA chain to the wrong anchor"
    (chain ecLeaf [ecRoot] == (.untrusted, .selfSignedNotAnchor 1, 2)))
  let ecDer := ecLeaf.der
  -- the last byte of the DER is the last byte of `s` inside the ECDSA-Sig-Value
  match parseCert lim (ecDer.set! (ecDer.size - 1) (ecDer.get! (ecDer.size - 1) ^^^ 1)) with
  | .ok c => f := f + (← check "ECDSA bad signature"
      (chain c [] (anchors := [ecRoot]) == (.untrusted, .badSignature 0, 1)))
  | .error _ => f := f + (← check "ECDSA bad signature parses" false)
  -- DER entry point
  f := f + (← check "verifyChainDer good"
    (summary (verifyChainDer lim [root.der] [inter.der, ByteArray.mk #[1, 2, 3]] now leafDer) ==
      (.trusted, .ok, 3)))
  f := f + (← check "verifyChainDer bad signer"
    (match (verifyChainDer lim [root.der] [] now (ByteArray.mk #[0x30, 0])).reason with
      | .badCertificate _ => true | _ => false))
  -- mutations: no single-bit flip of the RSA or the ECDSA leaf is trusted
  let mut trustedMutants := 0
  for (der, anchors, bag) in [(leafDer, [root.der], [inter.der]), (ecDer, [ecRoot.der], [])] do
    for i in [0:der.size] do
      for bit in [0, 7] do
        let m := der.set! i (der.get! i ^^^ (1 <<< bit.toUInt8))
        if (verifyChainDer lim anchors bag now m).status == .trusted then
          trustedMutants := trustedMutants + 1
  f := f + (← check s!"mutants never trusted ({trustedMutants})" (trustedMutants == 0))
  -- task 14.17: hostile bags and keys, long INTEGERs
  f := f + (← adversarial)
  return f

end SafePdf.Tests.X509
