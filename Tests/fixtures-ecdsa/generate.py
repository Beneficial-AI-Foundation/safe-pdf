"""Generate ECDSA signature vectors with OpenSSL for `Tests/Ecdsa.lean` (task 14.4).

Usage: python3 -I Tests/fixtures-ecdsa/generate.py [OUT]
       (default: Tests/fixtures-ecdsa/generated.txt)

Fresh throwaway P-256 and P-384 keys every run, so the output differs between runs; the
committed `generated.txt` is one such run. Valid signatures come from `openssl dgst -sign`
(DER `ECDSA-Sig-Value`) and are checked with `openssl dgst -verify` before they are written.
The negative cases are derived here: changed message, wrong hash, another key's signature,
`(r, n - s)` (valid: ECDSA malleability), r or s equal to 0 or n or s + n, DER encoding
errors (long-form length, padded integer, trailing byte), public keys off the curve, with a
coordinate >= p, the infinity encoding, hybrid and truncated encodings, a compressed key
whose x has no square root, the other curve's key, and a signature whose `u1*G + u2*Q` is
the point at infinity (r chosen as -e/d mod n from the throwaway private key d). Standard
library only; exits 0 with a message when `openssl` is missing.

Output: blocks of `key = value` lines separated by blank lines. Keys: name, curve
(P-256|P-384), hash (SHA256|SHA384|SHA512), Q (SEC 1 public key, hex), Msg, S (DER signature,
hex), Result (`P`, or `F` and the expected `Ecdsa.Failure` constructor name).
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

CURVES = {
    "P-256": {
        "ossl": "prime256v1",
        "p": 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF,
        "b": 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
        "n": 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551,
        "len": 32,
    },
    "P-384": {
        "ossl": "secp384r1",
        "p": 2**384 - 2**128 - 2**96 + 2**32 - 1,
        "b": int("b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875a"
                 "c656398d8a2ed19d2a85c8edd3ec2aef", 16),
        "n": int("ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf"
                 "581a0db248b0a77aecec196accc52973", 16),
        "len": 48,
    },
}
HASHES = {"SHA256": "sha256", "SHA384": "sha384", "SHA512": "sha512"}
MSG = b"safe-pdf task 14.4: ECDSA signature verification test message"


def run(args, data=None):
    return subprocess.run(args, input=data, capture_output=True, check=True).stdout


def der_len(n):
    if n < 0x80:
        return bytes([n])
    if n < 0x100:
        return bytes([0x81, n])
    return bytes([0x82, n >> 8, n & 0xFF])


def der_int(v):
    b = v.to_bytes(max(1, (v.bit_length() + 7) // 8), "big")
    if b[0] & 0x80:
        b = b"\x00" + b
    return b"\x02" + der_len(len(b)) + b


def der_sig(r, s):
    body = der_int(r) + der_int(s)
    return b"\x30" + der_len(len(body)) + body


def parse_sig(sig):
    assert sig[0] == 0x30 and sig[1] < 0x80 and sig[1] + 2 == len(sig)
    i = 2
    out = []
    for _ in range(2):
        assert sig[i] == 2
        ln = sig[i + 1]
        out.append(int.from_bytes(sig[i + 2:i + 2 + ln], "big"))
        i += 2 + ln
    assert i == len(sig)
    return out[0], out[1]


def digest_int(curve, hname, msg):
    h = hashlib.new(HASHES[hname], msg).digest()
    e = int.from_bytes(h, "big")
    bits = 8 * len(h)
    nbits = CURVES[curve]["n"].bit_length()
    return e >> (bits - nbits) if bits > nbits else e


def keygen(tmp, curve, suffix=""):
    path = os.path.join(tmp, "k-%s%s.pem" % (curve, suffix))
    run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt",
         "ec_paramgen_curve:" + CURVES[curve]["ossl"], "-out", path])
    text = run(["openssl", "pkey", "-in", path, "-text", "-noout"]).decode()
    m = re.search(r"priv:\s*\n((?:\s+[0-9a-f:]+\n)+)", text)
    d = int(re.sub(r"[^0-9a-f]", "", m.group(1)), 16)
    ln = CURVES[curve]["len"]
    spki = run(["openssl", "pkey", "-in", path, "-pubout", "-outform", "DER"])
    point = spki[-(2 * ln + 1):]
    assert point[0] == 4
    spki_c = run(["openssl", "pkey", "-in", path, "-pubout", "-outform", "DER",
                  "-ec_conv_form", "compressed"])
    cpoint = spki_c[-(ln + 1):]
    assert cpoint[0] in (2, 3) and cpoint[1:] == point[1:ln + 1]
    return path, d, point, cpoint


def sign(tmp, key, hname, msg):
    mpath = os.path.join(tmp, "msg")
    spath = os.path.join(tmp, "sig")
    with open(mpath, "wb") as f:
        f.write(msg)
    sig = run(["openssl", "dgst", "-" + HASHES[hname], "-sign", key, mpath])
    with open(spath, "wb") as f:
        f.write(sig)
    out = run(["openssl", "dgst", "-" + HASHES[hname], "-verify", key, "-signature", spath,
               mpath])
    assert b"Verified OK" in out
    return sig


def no_sqrt_x(curve):
    c = CURVES[curve]
    p = c["p"]
    x = 1
    while True:
        rhs = (x * x * x - 3 * x + c["b"]) % p
        if pow(rhs, (p - 1) // 2, p) == p - 1:
            return x
        x += 1


def main():
    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "generated.txt")
    if shutil.which("openssl") is None:
        print("generate.py: openssl not found; nothing generated")
        return
    version = run(["openssl", "version"]).decode().split()[1]
    blocks = []

    def add(name, curve, hname, q, msg, sig, result):
        blocks.append("name = %s\ncurve = %s\nhash = %s\nQ = %s\nMsg = %s\nS = %s\nResult = %s"
                      % (name, curve, hname, q.hex(), msg.hex(), sig.hex(), result))

    with tempfile.TemporaryDirectory() as tmp:
        keys = {c: keygen(tmp, c) for c in CURVES}
        keys2 = {c: keygen(tmp, c, "-2") for c in CURVES}
        for curve, c in CURVES.items():
            key, d, q, qc = keys[curve]
            other = "P-384" if curve == "P-256" else "P-256"
            oq = keys[other][2]
            n, p, ln = c["n"], c["p"], c["len"]
            tag = curve.lower().replace("-", "")
            sigs = {}
            for h in HASHES:
                sigs[h] = sign(tmp, key, h, MSG)
                add("%s-%s-ok" % (tag, h.lower()), curve, h, q, MSG, sigs[h], "P")
            s256 = sigs["SHA256"]
            r, s = parse_sig(s256)
            add(tag + "-compressed-key-ok", curve, "SHA256", qc, MSG, s256, "P")
            add(tag + "-malleable-ok", curve, "SHA256", q, MSG, der_sig(r, n - s), "P")
            add(tag + "-message-changed", curve, "SHA256", q, MSG + b"!", s256, "F invalid")
            add(tag + "-wrong-hash", curve, "SHA384", q, MSG, s256, "F invalid")
            add(tag + "-other-key", curve, "SHA256", q, MSG,
                sign(tmp, keys2[curve][0], "SHA256", MSG), "F invalid")
            add(tag + "-r-changed", curve, "SHA256", q, MSG, der_sig(r ^ 1, s), "F invalid")
            add(tag + "-s-changed", curve, "SHA256", q, MSG, der_sig(r, s ^ 2), "F invalid")
            for what, rr, ss in (("r-zero", 0, s), ("s-zero", r, 0), ("r-eq-n", n, s),
                                 ("s-eq-n", r, n), ("s-plus-n", r, s + n),
                                 ("r-plus-n", r + n, s)):
                add("%s-%s" % (tag, what), curve, "SHA256", q, MSG, der_sig(rr, ss),
                    "F signatureOutOfRange")
            # u1*G + u2*Q = infinity: e + r*d = 0 (mod n).
            e = digest_int(curve, "SHA256", MSG)
            r_inf = (-e * pow(d, n - 2, n)) % n
            add(tag + "-sum-at-infinity", curve, "SHA256", q, MSG, der_sig(r_inf, 1),
                "F invalid")
            # DER encoding errors.
            body = s256[2:]
            add(tag + "-der-long-length", curve, "SHA256", q, MSG,
                b"\x30\x81" + bytes([len(body)]) + body, "F badSignatureEncoding")
            pad_r = b"\x02" + bytes([ln + 2]) + b"\x00\x00" + r.to_bytes(ln, "big")
            body2 = pad_r + der_int(s)
            add(tag + "-der-padded-integer", curve, "SHA256", q, MSG,
                b"\x30" + der_len(len(body2)) + body2, "F badSignatureEncoding")
            add(tag + "-der-trailing-byte", curve, "SHA256", q, MSG, s256 + b"\x00",
                "F badSignatureEncoding")
            add(tag + "-der-truncated", curve, "SHA256", q, MSG, s256[:-1],
                "F badSignatureEncoding")
            # Public-key failures.
            y = int.from_bytes(q[ln + 1:], "big")
            off = b"\x04" + q[1:ln + 1] + ((y + 1) % p).to_bytes(ln, "big")
            add(tag + "-key-off-curve", curve, "SHA256", off, MSG, s256, "F notOnCurve")
            big = b"\x04" + p.to_bytes(ln, "big") + q[ln + 1:]
            add(tag + "-key-x-eq-p", curve, "SHA256", big, MSG, s256, "F badPoint")
            add(tag + "-key-y-eq-p", curve, "SHA256", b"\x04" + q[1:ln + 1] + p.to_bytes(ln, "big"),
                MSG, s256, "F badPoint")
            add(tag + "-key-infinity", curve, "SHA256", b"\x00", MSG, s256,
                "F pointAtInfinity")
            add(tag + "-key-hybrid", curve, "SHA256", bytes([6 + (y & 1)]) + q[1:], MSG,
                s256, "F badPoint")
            add(tag + "-key-truncated", curve, "SHA256", q[:-1], MSG, s256, "F badPoint")
            add(tag + "-key-empty", curve, "SHA256", b"", MSG, s256, "F badPoint")
            xn = no_sqrt_x(curve)
            add(tag + "-key-compressed-no-sqrt", curve, "SHA256",
                b"\x02" + xn.to_bytes(ln, "big"), MSG, s256, "F notOnCurve")
            add(tag + "-key-compressed-wrong-parity", curve, "SHA256",
                bytes([5 - qc[0]]) + qc[1:], MSG, s256, "F invalid")
            add(tag + "-key-other-curve", curve, "SHA256", oq, MSG, s256, "F badPoint")
    with open(out_path, "w", encoding="ascii") as f:
        f.write("# Generated by Tests/fixtures-ecdsa/generate.py (OpenSSL %s); throwaway keys.\n\n"
                % version)
        f.write("\n\n".join(blocks) + "\n")
    print("generate.py: wrote %d cases to %s" % (len(blocks), out_path))


if __name__ == "__main__":
    main()
