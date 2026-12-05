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
  return f

end SafePdf.Tests.X509
