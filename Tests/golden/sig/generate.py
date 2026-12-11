#!/usr/bin/env python3
"""Signed-fixture matrix for the signature differential (task 14.12).

Usage:
    python3 -I Tests/golden/sig/generate.py [OUTDIR]   # write the fixtures (fresh keys)
    python3 -I Tests/golden/sig/generate.py --check    # re-verify the committed ones (openssl)

Extends 14.8's generator (`Tests/fixtures-sig-verify/generate.py`, imported by path for its
PDF layout helpers `obj`, `section`, `startxref`, `der_len`): the same one-page document with
an AcroForm signature field `Sig1` on page 1, a fixed-width `/ByteRange` placeholder and a
zero `/Contents` placeholder, patched in place after signing so no byte moves. Unlike 14.8, the
placeholder is sized per signature (a trial signature over dummy bytes, plus 64 bytes of slack)
so the files stay small (about 4-6 KB each).

Throwaway keys every run (OpenSSL, deleted with the temporary directory); the committed files
are one run, the golden verdicts (`*.pdf.expected`) were made from them. Fixed validity
2026-01-01 .. 2036-01-01, so the goldens use `SAFEPDF_NOW=1796472000` (2026-12-05 12:00:00Z).

PKI:
  root.der              RSA-2048 root CA (self-signed, SHA-256): the only anchor
  RSA leaves            RSA-2048 / RSA-3072, issued by the root (sha256WithRSAEncryption)
  EC CA                 ECDSA P-384 intermediate (pathlen 0), issued by the root; carried in
                        each EC signature's certificate bag (`-certfile`)
  EC leaves             ECDSA P-256 / P-384, issued by the EC CA (ecdsa-with-SHA384)

The matrix (a representative subset, 18 of the 54 combinations key x padding x hash x
SubFilter): every (key, hash) pair once, the SubFilter a Latin square over them
(SubFilter = (key + hash) mod 3), and every RSA cell in both paddings. So every pair of
factors occurs at least once (key x hash, key x SubFilter, hash x SubFilter, padding x each):

  key       hash     SubFilter                 RSA paddings
  rsa2048   sha256   ETSI.CAdES.detached       pkcs1, pss
  rsa2048   sha384   adbe.pkcs7.detached       pkcs1, pss
  rsa2048   sha512   adbe.pkcs7.sha1           pkcs1, pss
  rsa3072   sha256   adbe.pkcs7.detached       pkcs1, pss
  rsa3072   sha384   adbe.pkcs7.sha1           pkcs1, pss
  rsa3072   sha512   ETSI.CAdES.detached       pkcs1, pss
  p256      sha256   adbe.pkcs7.sha1           -
  p256      sha384   ETSI.CAdES.detached       -
  p256      sha512   adbe.pkcs7.detached       -
  p384      sha256   ETSI.CAdES.detached       -
  p384      sha384   adbe.pkcs7.detached       -
  p384      sha512   adbe.pkcs7.sha1           -

File names: `<key>[-<padding>]-<hash>-<subfilter>.pdf` with subfilter `cades`, `detached` or
`sha1` (for `adbe.pkcs7.sha1` the hash is the SignerInfo's digest over the encapsulated SHA-1
of the covered bytes). PSS signatures use `rsa_pss_saltlen:digest` (salt = hash length) and
MGF1 with the same hash (OpenSSL's default).

Multi-revision files:
  annotated.pdf         rsa2048-pkcs1-sha256 adbe.pkcs7.detached, then an incremental update
                        adding a text annotation (object 8) to the page (object 3): valid,
                        2 objects changed after signing
  two-sigs.pdf          two signature fields; Sig1 (RSA-2048, adbe.pkcs7.detached) signed in
                        revision 1, then Sig2 (P-256, ETSI.CAdES.detached) filled in by an
                        incremental update and signed over the whole file: Sig1 valid with
                        2 objects changed (Sig2's widget changed, its signature added), Sig2
                        valid, covers the whole document
  two-sigs-annotated.pdf  two-sigs.pdf plus the annotation update (object 10 added, page 3
                        changed): Sig1 4 changes, Sig2 2

Every signature is verified with `openssl cms -verify -noverify` before it is written.
Standard library only; exits 0 with a message when `openssl` is missing.
"""
import hashlib
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))


def _load_g14():
    path = os.path.join(ROOT, "Tests", "fixtures-sig-verify", "generate.py")
    spec = importlib.util.spec_from_file_location("sig_verify_generate", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


G = _load_g14()
obj, section, startxref, run = G.obj, G.section, G.startxref, G.run

HEADER = G.HEADER
BR_WIDTH = G.BR_WIDTH
BR_MARK = G.BR_MARK
ROOT_SUBJ = "/CN=safe-pdf matrix root/O=safe-pdf tests"
ECCA_SUBJ = "/CN=safe-pdf matrix EC CA/O=safe-pdf tests"
VALID = ("20260101000000Z", "20360101000000Z")

KEYS = ["rsa2048", "rsa3072", "p256", "p384"]
HASHES = ["sha256", "sha384", "sha512"]
SUBFILTERS = [("cades", b"ETSI.CAdES.detached"), ("detached", b"adbe.pkcs7.detached"),
              ("sha1", b"adbe.pkcs7.sha1")]


def matrix():
    """(name, key, padding or None, hash, subfilter code, subfilter name)."""
    out = []
    for ki, key in enumerate(KEYS):
        for hi, h in enumerate(HASHES):
            code, sf = SUBFILTERS[(ki + hi) % 3]
            pads = ["pkcs1", "pss"] if key.startswith("rsa") else [None]
            for pad in pads:
                parts = [key] + ([pad] if pad else []) + [h, code]
                out.append(("-".join(parts) + ".pdf", key, pad, h, code, sf))
    return out


# ---------------------------------------------------------------------------------------
# PDF layout (placeholder sized per signature)

def contents_mark(nbytes):
    return b"<" + b"00" * nbytes + b">"


def sig_dict(subfilter, nbytes):
    return (b"<< /Type /Sig /Filter /Adobe.PPKLite /SubFilter /" + subfilter +
            b" /ByteRange " + BR_MARK + b" /Contents " + contents_mark(nbytes) +
            b" /M (D:20261205000000Z) >>")


def widget(num, name, v):
    vref = b" /V %d 0 R" % v if v else b""
    return obj(num, b"<< /Type /Annot /Subtype /Widget /FT /Sig /T (" + name + b")" + vref +
               b" /Rect [ 0 0 0 0 ] /F 132 /P 3 0 R >>")


def catalog(fields):
    return obj(1, b"<< /Type /Catalog /Pages 2 0 R /AcroForm << /Fields [ " + fields +
               b" ] /SigFlags 3 >> >>")


PAGES = obj(2, b"<< /Type /Pages /Kids [ 3 0 R ] /Count 1 >>")
NOTE = obj(6, b"<< /Type /Annot /Subtype /Text /Rect [ 10 10 30 30 ] /Contents (original) >>")
INFO = obj(7, b"<< /Producer (safe-pdf signature matrix fixture) >>")
def new_note(num):
    return obj(num, b"<< /Type /Annot /Subtype /Text /Rect [ 40 40 60 60 ] /Contents (added) >>")


def page(annots):
    return obj(3, b"<< /Type /Page /Parent 2 0 R /MediaBox [ 0 0 200 200 ] /Annots [ %s ] >>"
               % annots)


def one_sig(subfilter, nbytes):
    objs = [(1, catalog(b"4 0 R")), (2, PAGES), (3, page(b"4 0 R 6 0 R")),
            (4, widget(4, b"Sig1", 5)), (5, obj(5, sig_dict(subfilter, nbytes))), (6, NOTE),
            (7, INFO)]
    return section(HEADER, objs, b"/Size 8 /Root 1 0 R /Info 7 0 R")


def layout(data, nbytes):
    """Patch the (only remaining) ByteRange placeholder; return (data, a, b, covered)."""
    i = data.index(BR_MARK)
    a = data.index(contents_mark(nbytes), i)
    b = a + 2 * nbytes + 2
    c = len(data) - b
    txt = (b"[0 %d %d %d" % (a, b, c)).ljust(BR_WIDTH - 1) + b"]"
    data = data[:i] + txt + data[i + BR_WIDTH:]
    return data, a, b, data[:a] + data[b:]


def fill(data, a, b, sig):
    hexsig = sig.hex().encode()
    if len(hexsig) + 2 > b - a:
        raise SystemExit("generate.py: signature larger than the /Contents placeholder")
    token = b"<" + hexsig.ljust(b - a - 2, b"0") + b">"
    return data[:a] + token + data[b:]


# ---------------------------------------------------------------------------------------
# Keys, certificates, signing

class Pki:
    def __init__(self, tmp):
        self.tmp = tmp

    def t(self, name):
        return os.path.join(self.tmp, name)

    def key(self, name, alg):
        if alg.startswith("rsa"):
            run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt",
                 f"rsa_keygen_bits:{alg[3:]}", "-out", self.t(name + ".key")])
        else:
            curve = {"p256": "P-256", "p384": "P-384"}[alg]
            run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt",
                 f"ec_paramgen_curve:{curve}", "-out", self.t(name + ".key")])

    def root(self):
        self.key("root", "rsa2048")
        run(["openssl", "req", "-x509", "-new", "-key", self.t("root.key"), "-subj", ROOT_SUBJ,
             "-set_serial", "1", "-not_before", VALID[0], "-not_after", VALID[1], "-sha256",
             "-addext", "basicConstraints=critical,CA:TRUE",
             "-addext", "keyUsage=critical,keyCertSign,cRLSign",
             "-addext", "subjectKeyIdentifier=hash", "-out", self.t("root.pem")])

    def issue(self, name, alg, subj, serial, issuer, md, ext):
        self.key(name, alg)
        run(["openssl", "req", "-new", "-key", self.t(name + ".key"), "-subj", subj,
             "-out", self.t(name + ".csr")])
        with open(self.t(name + ".ext"), "w") as f:
            f.write("[v3]\n" + ext + "subjectKeyIdentifier=hash\nauthorityKeyIdentifier=keyid\n")
        run(["openssl", "x509", "-req", "-in", self.t(name + ".csr"), "-CA",
             self.t(issuer + ".pem"), "-CAkey", self.t(issuer + ".key"), "-set_serial",
             str(serial), "-not_before", VALID[0], "-not_after", VALID[1], "-" + md,
             "-extfile", self.t(name + ".ext"), "-extensions", "v3",
             "-out", self.t(name + ".pem")])

    def ca(self):
        self.issue("ecca", "p384", ECCA_SUBJ, 2, "root", "sha256",
                   "basicConstraints=critical,CA:TRUE,pathlen:0\n"
                   "keyUsage=critical,keyCertSign,cRLSign\n")

    def leaf(self, name, alg, serial):
        issuer, md = ("root", "sha256") if alg.startswith("rsa") else ("ecca", "sha384")
        self.issue(name, alg, f"/CN=safe-pdf matrix {name}/O=safe-pdf tests", serial, issuer, md,
                   "basicConstraints=CA:FALSE\n"
                   "keyUsage=critical,digitalSignature,nonRepudiation\n")

    def der(self, name):
        return run(["openssl", "x509", "-in", self.t(name + ".pem"), "-outform", "DER"])

    def cms(self, signer, content, md, pad, cades, detached):
        src = self.t("content.bin")
        with open(src, "wb") as f:
            f.write(content)
        args = ["openssl", "cms", "-sign", "-binary", "-in", src, "-signer",
                self.t(signer + ".pem"), "-inkey", self.t(signer + ".key"), "-md", md,
                "-outform", "DER", "-out", self.t("sig.der")]
        if pad == "pss":
            args += ["-keyopt", "rsa_padding_mode:pss", "-keyopt", "rsa_pss_saltlen:digest"]
        if not signer.startswith("rsa"):
            args += ["-certfile", self.t("ecca.pem")]
        if cades:
            args.append("-cades")
        if not detached:
            args.append("-nodetach")
        run(args)
        verify = ["openssl", "cms", "-verify", "-noverify", "-binary", "-inform", "DER",
                  "-in", self.t("sig.der"), "-out", self.t("out.bin")]
        if detached:
            verify += ["-content", src]
        run(verify)
        with open(self.t("sig.der"), "rb") as f:
            return f.read()

    def sign_pdf(self, data, subfilter, signer, md, pad):
        """Lay out `data` (built by `data(nbytes)`), sign and fill. `subfilter` is the
        SubFilter name (bytes)."""
        legacy = subfilter == b"adbe.pkcs7.sha1"
        cades = subfilter == b"ETSI.CAdES.detached"

        def content(cov):
            return hashlib.sha1(cov).digest() if legacy else cov

        trial = self.cms(signer, content(b"trial"), md, pad, cades, not legacy)
        nbytes = len(trial) + 64
        d, a, b, cov = layout(data(nbytes), nbytes)
        return fill(d, a, b, self.cms(signer, content(cov), md, pad, cades, not legacy))


def gen(out, tmp):
    p = Pki(tmp)
    p.root()
    p.ca()
    for serial, key in enumerate(KEYS, start=101):
        p.leaf(key, key, serial)
    files = {"root.der": p.der("root")}
    for name, key, pad, h, _code, sf in matrix():
        files[name] = p.sign_pdf(lambda n, sf=sf: one_sig(sf, n), sf, key, h, pad)

    rsa = p.sign_pdf(lambda n: one_sig(b"adbe.pkcs7.detached", n), b"adbe.pkcs7.detached",
                     "rsa2048", "sha256", "pkcs1")

    def annotate(data, num, annots):
        return section(data, [(3, page(annots)), (num, new_note(num))],
                       b"/Size %d /Root 1 0 R /Info 7 0 R" % (num + 1), prev=startxref(data))

    files["annotated.pdf"] = annotate(rsa, 8, b"4 0 R 6 0 R 8 0 R")

    # Two signature fields: Sig1 signed in revision 1, Sig2 filled in and signed in revision 2.
    def two_base(n):
        objs = [(1, catalog(b"4 0 R 8 0 R")), (2, PAGES), (3, page(b"4 0 R 8 0 R 6 0 R")),
                (4, widget(4, b"Sig1", 5)), (5, obj(5, sig_dict(b"adbe.pkcs7.detached", n))),
                (6, NOTE), (7, INFO), (8, widget(8, b"Sig2", None))]
        return section(HEADER, objs, b"/Size 9 /Root 1 0 R /Info 7 0 R")

    first = p.sign_pdf(two_base, b"adbe.pkcs7.detached", "rsa2048", "sha256", "pkcs1")

    def two_update(n):
        return section(first, [(8, widget(8, b"Sig2", 9)),
                               (9, obj(9, sig_dict(b"ETSI.CAdES.detached", n)))],
                       b"/Size 10 /Root 1 0 R /Info 7 0 R", prev=startxref(first))

    two = p.sign_pdf(two_update, b"ETSI.CAdES.detached", "p256", "sha256", None)
    files["two-sigs.pdf"] = two
    files["two-sigs-annotated.pdf"] = annotate(two, 10, b"4 0 R 8 0 R 6 0 R 10 0 R")

    os.makedirs(out, exist_ok=True)
    for name, data in sorted(files.items()):
        with open(os.path.join(out, name), "wb") as f:
            f.write(data)
        print(f"wrote {name} ({len(data)} bytes)")


# ---------------------------------------------------------------------------------------
# --check

def signatures(data):
    """(subfilter, a, b, c, contents DER) for every `/ByteRange [...]` in the raw bytes."""
    out = []
    i = 0
    while True:
        i = data.find(b"/ByteRange [", i)
        if i < 0:
            return out
        nums = data[i + 12:data.index(b"]", i)].split()
        _, a, b, c = (int(x) for x in nums)
        j = data.rfind(b"/SubFilter /", 0, i)
        sf = data[j + 12:].split()[0]
        out.append((sf, a, b, c, bytes.fromhex(data[a + 1:b - 1].decode())))
        i += 1


def check():
    names = sorted(n for n in os.listdir(HERE) if n.endswith(".pdf"))
    if not names:
        raise SystemExit("generate.py --check: no fixtures")
    with tempfile.TemporaryDirectory() as tmp:
        for name in names:
            data = open(os.path.join(HERE, name), "rb").read()
            for k, (sf, a, b, c, sig) in enumerate(signatures(data), start=1):
                cov = data[:a] + data[b:b + c]
                src = os.path.join(tmp, "c.bin")
                with open(src, "wb") as f:
                    f.write(cov)
                with open(os.path.join(tmp, "s.der"), "wb") as f:
                    f.write(sig.rstrip(b"\x00"))
                args = ["openssl", "cms", "-verify", "-noverify", "-binary", "-inform", "DER",
                        "-in", os.path.join(tmp, "s.der"), "-out", os.path.join(tmp, "o.bin")]
                if sf != b"adbe.pkcs7.sha1":
                    args += ["-content", src]
                r = subprocess.run(args, capture_output=True)
                ok = r.returncode == 0
                if ok and sf == b"adbe.pkcs7.sha1":
                    ok = open(os.path.join(tmp, "o.bin"), "rb").read() == hashlib.sha1(cov).digest()
                if not ok:
                    raise SystemExit(f"generate.py --check: {name} signature {k} does not verify")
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
