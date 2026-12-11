"""Generate CMS SignedData fixtures with OpenSSL for `Tests/Cms.lean` (task 14.6).

Usage: python3 -I Tests/fixtures-cms/generate.py [OUTDIR]
       (default: Tests/fixtures-cms)

Fresh throwaway keys every run (RSA-2048, EC P-256, EC P-384; private keys live in a temporary
directory and are deleted), so the output differs between runs; the committed files are one
such run. Standard library only; exits 0 with a message when `openssl` is missing.

`content.bin` stands for the ByteRange bytes of a PDF signature. Every positive fixture is
checked with `openssl cms -verify -noverify` (or `openssl dgst -verify` for the bare PKCS#1
case) before it is written. Files (`*.der` are DER CMS ContentInfo unless noted):

Positive
  rsa-sha256-attrs      RSA, SHA-256, signed attributes (contentType, signingTime,
                        messageDigest, ...), detached
  rsa-sha256-noattr     RSA, SHA-256, no signed attributes (signature over the content digest)
  rsa-sha512-attrs      RSA, SHA-512, signed attributes
  rsa-ski               RSA, SHA-256, signer identified by subjectKeyIdentifier (-keyid)
  ec256-sha256-attrs    ECDSA P-256, SHA-256, signed attributes
  ec384-sha384-noattr   ECDSA P-384, SHA-384, no signed attributes
  cades-rsa             RSA, SHA-256, CAdES-BES: ESS signing-certificate-v2 (-cades)
  cades-ec              ECDSA P-256, SHA-256, CAdES-BES
  pss-sha256            RSASSA-PSS, SHA-256, MGF1-SHA-256, salt 32, signed attributes
  pss-sha384-noattr     RSASSA-PSS, SHA-384, salt 48, no signed attributes
  sha1-legacy           adbe.pkcs7.sha1: `openssl smime -sign -nodetach -md sha1` over
                        SHA-1(content.bin) (the encapsulated content), signed attributes
  sha1-legacy-noattr    the same with `openssl cms -sign -nodetach -noattr -md sha1`
  x509-rsa-sha1         adbe.x509.rsa_sha1: DER OCTET STRING holding the bare PKCS#1 v1.5
                        signature `openssl dgst -sha1 -sign` of content.bin
  x509-rsa-sha256       the same with SHA-256
  rsa.crt.der, ec256.crt.der, ec384.crt.der   the signer certificates
Negative
  two-signers           RSA and EC SignerInfos in one SignedData
  unknown-sigalg        rsa-sha256-attrs with the SignerInfo's signatureAlgorithm OID changed
                        to the unassigned 1.2.840.113549.1.1.99
  unknown-digest        rsa-sha256-attrs with the SignerInfo's digestAlgorithm changed to
                        SHA3-384 (2.16.840.1.101.3.4.2.9, not supported here)
  modified-attr         rsa-sha256-attrs with one digit of the signingTime changed
  wrong-cert            rsa-sha256-attrs with the bag certificate replaced by a certificate
                        with the same issuer and serial number but another key
  missing-cert          signed with -nocerts plus an unrelated -certfile: no bag certificate
                        matches the SignerInfo
  cades-ess-mismatch    cades-rsa with the bag certificate replaced by one with the same key,
                        issuer and serial but another validity: the signature still verifies,
                        the ESS certificate hash does not match
"""
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

SUBJ = "/CN=safe-pdf CMS test signer/O=safe-pdf tests"
SERIAL = "0x1234567890abcdef"


def run(args):
    r = subprocess.run(args, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    if r.returncode != 0:
        sys.stderr.write(r.stderr.decode(errors="replace"))
        raise SystemExit(f"generate.py: failed: {' '.join(args)}")


def der_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def replace_last(data, old, new):
    i = data.rfind(old)
    assert i >= 0, "pattern not found"
    return data[:i] + new + data[i + len(old):]


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join("Tests", "fixtures-cms")
    if shutil.which("openssl") is None:
        print("generate.py: openssl not found, nothing generated")
        return 0
    os.makedirs(out, exist_ok=True)
    tmp = tempfile.mkdtemp()
    try:
        return gen(out, tmp)
    finally:
        shutil.rmtree(tmp)


def gen(out, tmp):
    t = lambda name: os.path.join(tmp, name)
    o = lambda name: os.path.join(out, name)

    content = bytes((i * 37 + 11) % 256 for i in range(3000)) + b"%PDF-like bytes\n"
    with open(o("content.bin"), "wb") as f:
        f.write(content)

    # Keys and self-signed certificates (same subject and serial for the RSA twins).
    run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:2048",
         "-out", t("rsa.key")])
    run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:2048",
         "-out", t("other.key")])
    run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256",
         "-out", t("ec256.key")])
    run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-384",
         "-out", t("ec384.key")])

    def cert(key, name, days="3650", subj=SUBJ):
        run(["openssl", "req", "-x509", "-new", "-key", t(key), "-subj", subj, "-set_serial",
             SERIAL, "-days", days, "-sha256", "-out", t(name + ".pem")])
        run(["openssl", "x509", "-in", t(name + ".pem"), "-outform", "DER",
             "-out", t(name + ".der")])
        with open(t(name + ".der"), "rb") as f:
            return f.read()

    rsa_crt = cert("rsa.key", "rsa")
    twin_other = cert("other.key", "twin-other")       # same issuer/serial, another key
    twin_same = cert("rsa.key", "twin-same", days="3651")  # same key, another validity
    ec256_crt = cert("ec256.key", "ec256", subj="/CN=safe-pdf CMS EC test signer")
    ec384_crt = cert("ec384.key", "ec384", subj="/CN=safe-pdf CMS P-384 test signer")
    unrelated = cert("other.key", "unrelated", subj="/CN=unrelated")
    assert len(twin_other) == len(rsa_crt) and len(twin_same) == len(rsa_crt), \
        "twin certificates differ in length; rerun"
    for name, data in [("rsa.crt.der", rsa_crt), ("ec256.crt.der", ec256_crt),
                       ("ec384.crt.der", ec384_crt)]:
        with open(o(name), "wb") as f:
            f.write(data)

    def sign(name, crt, key, extra, src=o("content.bin"), tool="cms", verify=True):
        dst = t(name + ".der")
        run(["openssl", tool, "-sign", "-binary", "-in", src, "-signer", t(crt + ".pem"),
             "-inkey", t(key), "-outform", "DER", "-out", dst] + extra)
        if verify:
            args = ["openssl", "cms", "-verify", "-noverify", "-binary", "-inform", "DER",
                    "-in", dst, "-out", os.devnull]
            if "-nodetach" not in extra:
                args += ["-content", src]
            if "-cades" in extra:  # CAdES validation needs the chain: the self-signed signer
                args = [a for a in args if a != "-noverify"] + ["-cades", "-CAfile",
                                                                  t(crt + ".pem")]
            run(args)
        with open(dst, "rb") as f:
            return f.read()

    fx = {}
    fx["rsa-sha256-attrs"] = sign("a", "rsa", "rsa.key", ["-md", "sha256"])
    fx["rsa-sha256-noattr"] = sign("b", "rsa", "rsa.key", ["-md", "sha256", "-noattr"])
    fx["rsa-sha512-attrs"] = sign("c", "rsa", "rsa.key", ["-md", "sha512"])
    fx["rsa-ski"] = sign("d", "rsa", "rsa.key", ["-md", "sha256", "-keyid"])
    fx["ec256-sha256-attrs"] = sign("e", "ec256", "ec256.key", ["-md", "sha256"])
    fx["ec384-sha384-noattr"] = sign("f", "ec384", "ec384.key", ["-md", "sha384", "-noattr"])
    fx["cades-rsa"] = sign("g", "rsa", "rsa.key", ["-md", "sha256", "-cades"])
    fx["cades-ec"] = sign("h", "ec256", "ec256.key", ["-md", "sha256", "-cades"])
    fx["pss-sha256"] = sign("i", "rsa", "rsa.key", [
        "-md", "sha256", "-keyopt", "rsa_padding_mode:pss", "-keyopt", "rsa_pss_saltlen:32"])
    fx["pss-sha384-noattr"] = sign("j", "rsa", "rsa.key", [
        "-md", "sha384", "-noattr", "-keyopt", "rsa_padding_mode:pss",
        "-keyopt", "rsa_pss_saltlen:48"])

    # adbe.pkcs7.sha1: the encapsulated content is SHA-1 of the ByteRange bytes.
    with open(t("sha1.bin"), "wb") as f:
        f.write(hashlib.sha1(content).digest())
    fx["sha1-legacy"] = sign("k", "rsa", "rsa.key", ["-md", "sha1", "-nodetach"],
                             src=t("sha1.bin"), tool="smime")
    fx["sha1-legacy-noattr"] = sign("l", "rsa", "rsa.key", ["-md", "sha1", "-nodetach",
                                                           "-noattr"], src=t("sha1.bin"))

    # adbe.x509.rsa_sha1: a DER OCTET STRING holding the bare PKCS#1 v1.5 signature.
    run(["openssl", "pkey", "-in", t("rsa.key"), "-pubout", "-out", t("rsa.pub")])
    for md in ["sha1", "sha256"]:
        sig = t("x509-" + md + ".sig")
        run(["openssl", "dgst", "-" + md, "-sign", t("rsa.key"), "-out", sig, o("content.bin")])
        run(["openssl", "dgst", "-" + md, "-verify", t("rsa.pub"), "-signature", sig,
             o("content.bin")])
        with open(sig, "rb") as f:
            s = f.read()
        fx["x509-rsa-" + md] = bytes([0x04]) + der_len(len(s)) + s

    # Negative cases.
    fx["two-signers"] = sign("m", "rsa", "rsa.key", [
        "-md", "sha256", "-signer", t("ec256.pem"), "-inkey", t("ec256.key")])
    rsa_oid = bytes.fromhex("06092a864886f70d0101")
    base = fx["rsa-sha256-attrs"]
    i = base.rfind(rsa_oid)
    assert i >= 0
    fx["unknown-sigalg"] = base[:i + 10] + bytes([0x63]) + base[i + 11:]
    sha256_oid = bytes.fromhex("0609608648016503040201")
    fx["unknown-digest"] = replace_last(base, sha256_oid, bytes.fromhex("0609608648016503040209"))
    signing_time_oid = bytes.fromhex("06092a864886f70d010905")
    j = base.find(signing_time_oid)
    assert j >= 0 and base[j + 13] == 0x17  # SET { UTCTime
    k = j + 15 + 11  # the last digit of the seconds (YYMMDDHHMMSSZ)
    mutated = bytearray(base)
    mutated[k] = ord("0") + ((mutated[k] - ord("0") + 1) % 10)
    fx["modified-attr"] = bytes(mutated)
    fx["wrong-cert"] = base.replace(rsa_crt, twin_other)
    assert fx["wrong-cert"] != base
    fx["missing-cert"] = sign("n", "rsa", "rsa.key", [
        "-md", "sha256", "-nocerts", "-certfile", t("unrelated.pem")], verify=False)
    fx["cades-ess-mismatch"] = fx["cades-rsa"].replace(rsa_crt, twin_same)
    assert fx["cades-ess-mismatch"] != fx["cades-rsa"]

    for name, data in fx.items():
        with open(o(name + ".der"), "wb") as f:
            f.write(data)
    print(f"generate.py: wrote {len(fx)} CMS fixtures and 3 certificates to {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
