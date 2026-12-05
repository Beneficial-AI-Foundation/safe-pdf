"""Generate RSA signature vectors with OpenSSL for `Tests/Rsa.lean` (task 14.3).

Usage: python3 -I Tests/fixtures-rsa/generate.py [OUT]   (default: Tests/fixtures-rsa/generated.txt)

Fresh throwaway keys every run (2048 and 4096 bits), so the output differs between runs; the
committed `generated.txt` is one such run. Valid signatures come from `openssl dgst -sign`
(PKCS#1 v1.5 and PSS); malformed encodings (DigestInfo without NULL, a wrong OID, garbage
after the digest as in Bleichenbacher 2006, a bad padding string, block type 2, a PSS
trailer other than 0xbc) are built here and raised to the private exponent with Python's
`pow`, so they are real RSA signatures of a wrong encoding. Each valid signature is checked
with `openssl dgst -verify` before it is written. Standard library only; exits 0 with a
message when `openssl` is missing.

Output: blocks of `key = value` lines separated by blank lines. Keys: name, scheme
(pkcs1|pss), hash, mgf and sLen (pss), n, e (hex), Msg, S (hex), Result (`P`, or `F` and the
expected `Rsa.Failure` constructor name).
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

HASHES = {"SHA256": "sha256", "SHA384": "sha384", "SHA512": "sha512"}

PREFIX = {
    "sha256": bytes.fromhex("3031300d060960864801650304020105000420"),
    "sha384": bytes.fromhex("3041300d060960864801650304020205000430"),
    "sha512": bytes.fromhex("3051300d060960864801650304020305000440"),
}


def run(args, data=None):
    return subprocess.run(args, input=data, capture_output=True, check=True).stdout


def keygen(tmp, bits):
    path = os.path.join(tmp, "k%d.pem" % bits)
    run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:%d" % bits,
         "-out", path])
    pub = os.path.join(tmp, "k%d.pub" % bits)
    run(["openssl", "pkey", "-in", path, "-pubout", "-out", pub])
    text = run(["openssl", "rsa", "-in", path, "-text", "-noout"]).decode()

    def field(name):
        m = re.search(r"^%s:\s*\n((?:\s+[0-9a-f:]+\n)+)" % name, text, re.M)
        return int(re.sub(r"[\s:]", "", m.group(1)), 16)

    n = field("modulus")
    d = field("privateExponent")
    e = int(re.search(r"publicExponent: (\d+)", text).group(1))
    return {"path": path, "pub": pub, "n": n, "e": e, "d": d, "k": (n.bit_length() + 7) // 8}


def sign(key, tmp, msg, h, pss=None):
    mpath = os.path.join(tmp, "msg")
    with open(mpath, "wb") as f:
        f.write(msg)
    opts = []
    if pss is not None:
        slen, mgf = pss
        opts = ["-sigopt", "rsa_padding_mode:pss", "-sigopt", "rsa_pss_saltlen:%d" % slen,
                "-sigopt", "rsa_mgf1_md:%s" % mgf]
    sig = run(["openssl", "dgst", "-" + h, "-sign", key["path"]] + opts + [mpath])
    spath = os.path.join(tmp, "sig")
    with open(spath, "wb") as f:
        f.write(sig)
    out = run(["openssl", "dgst", "-" + h, "-verify", key["pub"]] + opts +
              ["-signature", spath, mpath])
    assert b"Verified OK" in out, out
    return sig


def raw_sign(key, em):
    assert len(em) == key["k"]
    m = int.from_bytes(em, "big")
    assert m < key["n"]
    return pow(m, key["d"], key["n"]).to_bytes(key["k"], "big")


def mgf1(h, seed, length):
    out = b""
    c = 0
    while len(out) < length:
        out += hashlib.new(h, seed + c.to_bytes(4, "big")).digest()
        c += 1
    return out[:length]


def pss_em(key, msg, h, salt, trailer=0xBC):
    mod_bits = key["n"].bit_length()
    em_bits = mod_bits - 1
    em_len = (em_bits + 7) // 8
    mhash = hashlib.new(h, msg).digest()
    hh = hashlib.new(h, b"\x00" * 8 + mhash + salt).digest()
    ps = b"\x00" * (em_len - len(salt) - len(hh) - 2)
    db = ps + b"\x01" + salt
    mask = mgf1(h, hh, len(db))
    masked = bytearray(x ^ y for x, y in zip(db, mask))
    masked[0] &= 0xFF >> (8 * em_len - em_bits)
    em = bytes(masked) + hh + bytes([trailer])
    return em.rjust(key["k"], b"\x00")


def v15_em(key, t):
    return b"\x00\x01" + b"\xff" * (key["k"] - len(t) - 3) + b"\x00" + t


def main():
    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join("Tests", "fixtures-rsa",
                                                                    "generated.txt")
    if shutil.which("openssl") is None:
        print("generate.py: openssl not found, skipped")
        return
    blocks = []
    with tempfile.TemporaryDirectory() as tmp:
        k2 = keygen(tmp, 2048)
        k4 = keygen(tmp, 4096)
        msg = b"safe-pdf task 14.3: RSA signature verification test message"
        other = b"safe-pdf task 14.3: a different message"

        def add(name, key, scheme, h, m, sig, result, slen=None, mgf=None):
            b = ["name = " + name, "scheme = " + scheme, "hash = " + h.upper()]
            if scheme == "pss":
                b += ["mgf = " + mgf.upper(), "sLen = %d" % slen]
            b += ["n = %x" % key["n"], "e = %x" % key["e"], "Msg = " + m.hex(),
                  "S = " + sig.hex(), "Result = " + result]
            blocks.append("\n".join(b))

        # PKCS#1 v1.5, valid.
        for h in ("sha256", "sha384", "sha512"):
            add("v15-%s-ok" % h, k2, "pkcs1", h, msg, sign(k2, tmp, msg, h), "P")
        add("v15-sha256-empty-ok", k2, "pkcs1", "sha256", b"", sign(k2, tmp, b"", "sha256"), "P")
        add("v15-4096-sha512-ok", k4, "pkcs1", "sha512", msg, sign(k4, tmp, msg, "sha512"), "P")
        s = sign(k2, tmp, msg, "sha256")
        # Wrong hash, changed message, modified signature.
        add("v15-wrong-hash", k2, "pkcs1", "sha512", msg, s, "F invalid")
        add("v15-msg-changed", k2, "pkcs1", "sha256", other, s, "F invalid")
        add("v15-sig-modified", k2, "pkcs1", "sha256", msg, s[:-1] + bytes([s[-1] ^ 1]),
            "F invalid")
        # Signature representative out of range, wrong lengths.
        add("v15-sig-eq-n", k2, "pkcs1", "sha256", msg, k2["n"].to_bytes(k2["k"], "big"),
            "F signatureOutOfRange")
        add("v15-sig-all-ff", k2, "pkcs1", "sha256", msg, b"\xff" * k2["k"],
            "F signatureOutOfRange")
        add("v15-sig-short", k2, "pkcs1", "sha256", msg, s[1:], "F badSignatureLength")
        add("v15-sig-long", k2, "pkcs1", "sha256", msg, b"\x00" + s, "F badSignatureLength")
        # Wrong encodings, really signed.
        d256 = hashlib.sha256(msg).digest()
        add("v15-raw-control-ok", k2, "pkcs1", "sha256", msg,
            raw_sign(k2, v15_em(k2, PREFIX["sha256"] + d256)), "P")
        no_null = bytes.fromhex("302f300b0609608648016503040201") + bytes.fromhex("0420") + d256
        add("v15-digestinfo-no-null", k2, "pkcs1", "sha256", msg, raw_sign(k2, v15_em(k2, no_null)),
            "F invalid")
        wrong_oid = bytes.fromhex("3031300d060960864801650304020305000420") + d256
        add("v15-digestinfo-wrong-oid", k2, "pkcs1", "sha256", msg,
            raw_sign(k2, v15_em(k2, wrong_oid)), "F invalid")
        t = PREFIX["sha256"] + d256
        garbage = b"\x00\x01" + b"\xff" * 8 + b"\x00" + t
        garbage += bytes((7 * i + 1) % 256 for i in range(k2["k"] - len(garbage)))
        add("v15-bb06-garbage-after-digest", k2, "pkcs1", "sha256", msg, raw_sign(k2, garbage),
            "F invalid")
        bad_ps = bytearray(v15_em(k2, t))
        bad_ps[40] = 0xFE
        add("v15-bad-padding-byte", k2, "pkcs1", "sha256", msg, raw_sign(k2, bytes(bad_ps)),
            "F invalid")
        bt2 = bytearray(v15_em(k2, t))
        bt2[1] = 0x02
        add("v15-block-type-2", k2, "pkcs1", "sha256", msg, raw_sign(k2, bytes(bt2)), "F invalid")
        # PSS, valid.
        for h, slen in (("sha256", 32), ("sha384", 48), ("sha512", 64), ("sha256", 0)):
            add("pss-%s-s%d-ok" % (h, slen), k2, "pss", h, msg, sign(k2, tmp, msg, h, (slen, h)),
                "P", slen, h)
        sm = sign(k2, tmp, msg, "sha256", (32, "sha512"))
        add("pss-sha256-mgf512-ok", k2, "pss", "sha256", msg, sm, "P", 32, "sha512")
        add("pss-4096-sha512-ok", k4, "pss", "sha512", msg,
            sign(k4, tmp, msg, "sha512", (64, "sha512")), "P", 64, "sha512")
        p = sign(k2, tmp, msg, "sha256", (32, "sha256"))
        add("pss-wrong-salt-len-20", k2, "pss", "sha256", msg, p, "F invalid", 20, "sha256")
        add("pss-wrong-salt-len-0", k2, "pss", "sha256", msg, p, "F invalid", 0, "sha256")
        add("pss-wrong-salt-len-33", k2, "pss", "sha256", msg, p, "F invalid", 33, "sha256")
        add("pss-wrong-hash", k2, "pss", "sha384", msg, p, "F invalid", 32, "sha384")
        add("pss-wrong-mgf", k2, "pss", "sha256", msg, sm, "F invalid", 32, "sha256")
        add("pss-msg-changed", k2, "pss", "sha256", other, p, "F invalid", 32, "sha256")
        add("pss-sig-modified", k2, "pss", "sha256", msg, p[:-1] + bytes([p[-1] ^ 0x80]),
            "F invalid", 32, "sha256")
        add("pss-sig-eq-n", k2, "pss", "sha256", msg, k2["n"].to_bytes(k2["k"], "big"),
            "F signatureOutOfRange", 32, "sha256")
        add("pss-sig-short", k2, "pss", "sha256", msg, p[1:], "F badSignatureLength", 32, "sha256")
        add("pss-salt-too-long", k2, "pss", "sha256", msg, p, "F modulusTooShort", 300, "sha256")
        salt = bytes(range(32))
        add("pss-raw-control-ok", k2, "pss", "sha256", msg, raw_sign(k2, pss_em(k2, msg, "sha256",
            salt)), "P", 32, "sha256")
        add("pss-bad-trailer", k2, "pss", "sha256", msg,
            raw_sign(k2, pss_em(k2, msg, "sha256", salt, trailer=0xBB)), "F invalid", 32, "sha256")
    with open(out_path, "w", encoding="ascii") as f:
        f.write("# Generated by Tests/fixtures-rsa/generate.py (OpenSSL %s); throwaway keys.\n\n"
                % run(["openssl", "version"]).decode().split()[1])
        f.write("\n\n".join(blocks) + "\n")
    print("wrote %d vectors to %s" % (len(blocks), out_path))


if __name__ == "__main__":
    main()
