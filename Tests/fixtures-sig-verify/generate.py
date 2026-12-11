#!/usr/bin/env python3
"""Really signed PDFs for the signature verdict (task 14.8, `Tests/Signatures.lean`).

Usage:
    python3 -I Tests/fixtures-sig-verify/generate.py [OUTDIR]   # write the fixtures
    python3 -I Tests/fixtures-sig-verify/generate.py --check    # re-verify the committed ones

Each PDF is a one-page document with an AcroForm signature field (`/T (Sig1)`, widget on
page 0) whose signature dictionary has a fixed-width `/ByteRange` placeholder and a
`/Contents` hex string of `CONTENTS_BYTES` zero bytes. After the layout is fixed the
ByteRange `[0 a b c]` is patched in (same width), the covered bytes `file[0, a) ++ file[b, b + c)`
are signed with OpenSSL and the DER signature is written into `/Contents`, zero padded. No byte
moves, so the ByteRange stays exact.

Fresh throwaway keys every run (private keys live in a temporary directory and are deleted),
so the output differs between runs; the committed files are one such run. Certificates have
fixed validity periods, so the tests can pass a fixed `now` (2026-12-05 12:00:00Z):

  root.der          test root CA (RSA-2048, self-signed, 2026-01-01 .. 2036-01-01): the anchor
  other-root.der    an unrelated root CA (same shape): the wrong anchor
  rsa.pdf           RSA-2048 leaf, adbe.pkcs7.detached, SHA-256, signed attributes
  ecdsa.pdf         ECDSA P-256 leaf, adbe.pkcs7.detached, SHA-256, signed attributes
  cades.pdf         RSA-2048 leaf, ETSI.CAdES.detached (`openssl cms -cades`: ESS
                    signing-certificate-v2)
  noattr.pdf        RSA-2048 leaf, adbe.pkcs7.detached, no signed attributes (`-noattr`)
  annotated.pdf     rsa.pdf plus an incremental update that adds a text annotation (object 8)
                    to the page (object 3): valid, 2 objects changed after signing
  tampered.pdf      rsa.pdf with one byte inside the first range changed (`original` ->
                    `origiNal` in the text annotation): digest mismatch
  expired.pdf       RSA-2048 leaf valid 2020-01-01 .. 2021-01-01: signer not trusted (expired)
  sha1.pdf          adbe.pkcs7.sha1 (the encapsulated content is SHA-1 of the covered bytes,
                    signed with `-md sha1`) by an RSA-1024 leaf whose certificate is itself
                    signed with SHA-1: valid, with weak-algorithm warnings
  x509-sha1.pdf     adbe.x509.rsa_sha1: `/Contents` is a DER OCTET STRING with a bare PKCS#1
                    v1.5 SHA-1 signature, `/Cert` the RSA-2048 leaf: valid, SHA-1 warning
  rfc3161.pdf       rsa.pdf's layout with `/SubFilter /ETSI.RFC3161` (a document timestamp
                    SubFilter this verifier does not check): unsupported

Every signature is checked with `openssl cms -verify -noverify` (or `openssl dgst -verify`)
before it is written. Standard library only; exits 0 with a message when `openssl` is missing.
"""
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
HEADER = b"%PDF-1.7\n%\xe2\xe3\xcf\xd3\n"
BR_WIDTH = 64
BR_MARK = b"[" + b"#" * (BR_WIDTH - 2) + b"]"
CONTENTS_BYTES = 4096
CONTENTS = b"<" + b"00" * CONTENTS_BYTES + b">"

ROOT_SUBJ = "/CN=safe-pdf verify test root/O=safe-pdf tests"
OTHER_SUBJ = "/CN=safe-pdf unrelated root/O=safe-pdf tests"
VALID = ("20260101000000Z", "20360101000000Z")
EXPIRED = ("20200101000000Z", "20210101000000Z")


def run(args, stdin=None):
    r = subprocess.run(args, input=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode != 0:
        sys.stderr.write(r.stderr.decode(errors="replace"))
        raise SystemExit(f"generate.py: failed: {' '.join(args)}")
    return r.stdout


# ---------------------------------------------------------------------------------------
# PDF layout

def obj(num, body):
    return b"%d 0 obj\n%s\nendobj\n" % (num, body)


def section(base, objs, trailer, prev=None):
    """Append objects and one classic xref section to `base`."""
    out = bytearray(base)
    ents = {}
    for num, b in objs:
        ents[num] = b"%010d %05d n\r\n" % (len(out), 0)
        out += b
    if prev is None:
        ents[0] = b"%010d 65535 f\r\n" % 0
    xref = len(out)
    out += b"xref\n"
    runs = []
    for n in sorted(ents):
        if runs and runs[-1][-1] + 1 == n:
            runs[-1].append(n)
        else:
            runs.append([n])
    for r in runs:
        out += b"%d %d\n" % (r[0], len(r))
        for n in r:
            out += ents[n]
    tr = trailer
    if prev is not None:
        tr += b" /Prev %d" % prev
    out += b"trailer\n<< " + tr + b" >>\nstartxref\n%d\n%%%%EOF\n" % xref
    return bytes(out)


def startxref(data):
    return int(data.rsplit(b"startxref\n", 1)[1].split(b"\n")[0])


CATALOG = obj(1, b"<< /Type /Catalog /Pages 2 0 R /AcroForm << /Fields [ 4 0 R ] "
                 b"/SigFlags 3 >> >>")
PAGES = obj(2, b"<< /Type /Pages /Kids [ 3 0 R ] /Count 1 >>")
WIDGET = obj(4, b"<< /Type /Annot /Subtype /Widget /FT /Sig /T (Sig1) /V 5 0 R "
                b"/Rect [ 0 0 0 0 ] /F 132 /P 3 0 R >>")
NOTE = obj(6, b"<< /Type /Annot /Subtype /Text /Rect [ 10 10 30 30 ] /Contents (original) >>")
INFO = obj(7, b"<< /Producer (safe-pdf signature verdict fixture) >>")
NEW = obj(8, b"<< /Type /Annot /Subtype /Text /Rect [ 40 40 60 60 ] /Contents (added) >>")


def page(annots):
    return obj(3, b"<< /Type /Page /Parent 2 0 R /MediaBox [ 0 0 200 200 ] /Annots [ %s ] >>"
               % annots)


def sig_dict(subfilter, extra=b""):
    return (b"<< /Type /Sig /Filter /Adobe.PPKLite /SubFilter /" + subfilter + extra +
            b" /ByteRange " + BR_MARK + b" /Contents " + CONTENTS +
            b" /M (D:20261205000000Z) >>")


def unsigned(subfilter, extra=b""):
    objs = [(1, CATALOG), (2, PAGES), (3, page(b"4 0 R 6 0 R")), (4, WIDGET),
            (5, obj(5, sig_dict(subfilter, extra))), (6, NOTE), (7, INFO)]
    return section(HEADER, objs, b"/Size 8 /Root 1 0 R /Info 7 0 R")


def layout(data):
    """Patch the ByteRange for `data`; return (data, a, b, covered bytes)."""
    i = data.index(BR_MARK)
    a = data.index(CONTENTS, i)
    b = a + len(CONTENTS)
    c = len(data) - b
    txt = (b"[0 %d %d %d" % (a, b, c)).ljust(BR_WIDTH - 1) + b"]"
    data = data[:i] + txt + data[i + BR_WIDTH:]
    return data, a, b, data[:a] + data[b:]


def fill(data, a, b, sig):
    hexsig = sig.hex().encode()
    if len(hexsig) > 2 * CONTENTS_BYTES:
        raise SystemExit("generate.py: signature larger than the /Contents placeholder")
    token = b"<" + hexsig.ljust(2 * CONTENTS_BYTES, b"0") + b">"
    assert len(token) == b - a
    return data[:a] + token + data[b:]


def der_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


# ---------------------------------------------------------------------------------------
# Keys, certificates, signing

class Pki:
    def __init__(self, tmp):
        self.tmp = tmp

    def t(self, name):
        return os.path.join(self.tmp, name)

    def key(self, name, alg):
        if alg.startswith("rsa"):
            bits = alg[3:]
            run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt", f"rsa_keygen_bits:{bits}",
                 "-out", self.t(name + ".key")])
        else:
            run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt",
                 "ec_paramgen_curve:P-256", "-out", self.t(name + ".key")])

    def root(self, name, subj, serial):
        self.key(name, "rsa2048")
        run(["openssl", "req", "-x509", "-new", "-key", self.t(name + ".key"), "-subj", subj,
             "-set_serial", str(serial), "-not_before", VALID[0], "-not_after", VALID[1],
             "-sha256", "-addext", "basicConstraints=critical,CA:TRUE",
             "-addext", "keyUsage=critical,keyCertSign,cRLSign",
             "-addext", "subjectKeyIdentifier=hash", "-out", self.t(name + ".pem")])

    def leaf(self, name, alg, serial, period=VALID, md="sha256"):
        self.key(name, alg)
        run(["openssl", "req", "-new", "-key", self.t(name + ".key"), "-subj",
             f"/CN=safe-pdf verify test {name}/O=safe-pdf tests", "-out", self.t(name + ".csr")])
        with open(self.t("leaf.ext"), "w") as f:
            f.write("[v3]\nbasicConstraints=CA:FALSE\n"
                    "keyUsage=critical,digitalSignature,nonRepudiation\n"
                    "subjectKeyIdentifier=hash\nauthorityKeyIdentifier=keyid\n")
        run(["openssl", "x509", "-req", "-in", self.t(name + ".csr"), "-CA", self.t("root.pem"),
             "-CAkey", self.t("root.key"), "-set_serial", str(serial), "-not_before", period[0],
             "-not_after", period[1], "-" + md, "-extfile", self.t("leaf.ext"),
             "-extensions", "v3", "-out", self.t(name + ".pem")])

    def der(self, name):
        return run(["openssl", "x509", "-in", self.t(name + ".pem"), "-outform", "DER"])

    def cms(self, signer, covered, md="sha256", extra=(), detached=True):
        src = self.t("covered.bin")
        with open(src, "wb") as f:
            f.write(covered)
        args = ["openssl", "cms", "-sign", "-binary", "-in", src, "-signer",
                self.t(signer + ".pem"), "-inkey", self.t(signer + ".key"), "-md", md,
                "-outform", "DER", "-out", self.t("sig.der")] + list(extra)
        if not detached:
            args.append("-nodetach")
        run(args)
        verify = ["openssl", "cms", "-verify", "-noverify", "-binary", "-inform", "DER",
                  "-in", self.t("sig.der"), "-out", os.devnull]
        if detached:
            verify += ["-content", src]
        run(verify)
        with open(self.t("sig.der"), "rb") as f:
            return f.read()

    def pkcs1(self, signer, covered, md="sha1"):
        src = self.t("covered.bin")
        with open(src, "wb") as f:
            f.write(covered)
        run(["openssl", "dgst", "-" + md, "-sign", self.t(signer + ".key"), "-out",
             self.t("sig.bin"), src])
        run(["openssl", "pkey", "-in", self.t(signer + ".key"), "-pubout", "-out",
             self.t("pub.pem")])
        run(["openssl", "dgst", "-" + md, "-verify", self.t("pub.pem"), "-signature",
             self.t("sig.bin"), src])
        with open(self.t("sig.bin"), "rb") as f:
            sig = f.read()
        return b"\x04" + der_len(len(sig)) + sig


def gen(out, tmp):
    p = Pki(tmp)
    p.root("root", ROOT_SUBJ, 1)
    p.root("other", OTHER_SUBJ, 2)
    p.leaf("rsa", "rsa2048", 101)
    p.leaf("ec", "ec", 102)
    p.leaf("expired", "rsa2048", 103, period=EXPIRED)
    p.leaf("legacy", "rsa1024", 104, md="sha1")
    files = {"root.der": p.der("root"), "other-root.der": p.der("other")}

    def detached(subfilter, signer, extra=()):
        data, a, b, cov = layout(unsigned(subfilter))
        return fill(data, a, b, p.cms(signer, cov, extra=extra))

    rsa = detached(b"adbe.pkcs7.detached", "rsa")
    files["rsa.pdf"] = rsa
    files["ecdsa.pdf"] = detached(b"adbe.pkcs7.detached", "ec")
    files["cades.pdf"] = detached(b"ETSI.CAdES.detached", "rsa", extra=["-cades"])
    files["noattr.pdf"] = detached(b"adbe.pkcs7.detached", "rsa", extra=["-noattr"])
    files["expired.pdf"] = detached(b"adbe.pkcs7.detached", "expired")
    files["rfc3161.pdf"] = detached(b"ETSI.RFC3161", "rsa")
    files["annotated.pdf"] = section(rsa, [(3, page(b"4 0 R 6 0 R 8 0 R")), (8, NEW)],
                                     b"/Size 9 /Root 1 0 R /Info 7 0 R", prev=startxref(rsa))
    i = rsa.index(b"(original)")
    files["tampered.pdf"] = rsa[:i] + b"(origiNal)" + rsa[i + 10:]

    data, a, b, cov = layout(unsigned(b"adbe.pkcs7.sha1"))
    files["sha1.pdf"] = fill(data, a, b, p.cms("legacy", hashlib.sha1(cov).digest(), md="sha1",
                                              detached=False))

    cert = p.der("rsa")
    data, a, b, cov = layout(unsigned(b"adbe.x509.rsa_sha1",
                                      b" /Cert <" + cert.hex().encode() + b">"))
    files["x509-sha1.pdf"] = fill(data, a, b, p.pkcs1("rsa", cov))

    os.makedirs(out, exist_ok=True)
    for name, data in sorted(files.items()):
        with open(os.path.join(out, name), "wb") as f:
            f.write(data)
        print(f"wrote {name} ({len(data)} bytes)")


def check():
    """Re-verify the committed signatures with OpenSSL (detached CMS ones)."""
    with tempfile.TemporaryDirectory() as tmp:
        for name in ["rsa.pdf", "ecdsa.pdf", "cades.pdf", "noattr.pdf", "expired.pdf",
                     "annotated.pdf"]:
            data = open(os.path.join(HERE, name), "rb").read()
            i = data.index(b"/ByteRange [")
            nums = data[i + 12:data.index(b"]", i)].split()
            _, a, b, c = (int(x) for x in nums)
            sig = bytes.fromhex(data[a + 1:b - 1].decode())
            src = os.path.join(tmp, "c.bin")
            with open(src, "wb") as f:
                f.write(data[:a] + data[b:b + c])
            with open(os.path.join(tmp, "s.der"), "wb") as f:
                f.write(sig.rstrip(b"\x00"))
            r = subprocess.run(["openssl", "cms", "-verify", "-noverify", "-binary", "-inform",
                                "DER", "-in", os.path.join(tmp, "s.der"), "-content", src,
                                "-out", os.devnull], capture_output=True)
            if r.returncode != 0:
                raise SystemExit(f"generate.py --check: {name} does not verify")
            print(f"ok {name}")


def main():
    if shutil.which("openssl") is None:
        print("generate.py: openssl not found, nothing done")
        return
    if len(sys.argv) > 1 and sys.argv[1] == "--check":
        check()
        return
    out = sys.argv[1] if len(sys.argv) > 1 else HERE
    with tempfile.TemporaryDirectory() as tmp:
        gen(out, tmp)


if __name__ == "__main__":
    main()
