"""Filter a NIST CAVP FIPS 186-3 RSA SigVer `.rsp` file for `Tests/Rsa.lean` (task 14.3).

Usage: python3 -I filter.py SRC DST (pkcs1|pss) SHA256-OF-SRC

Keeps the SHA-1 entries (task 14.2; SHA-1 is legacy-only) and, for PSS, drops the SHA-224 entries (no SHA-224 in
`Core.Crypt.Sha2`); drops the private fields p, q, d; strips the leading zeros of e. For
SHA-224 PKCS#1 v1.5 entries it adds `Digest = SHA-224(Msg)` (Python `hashlib`) before the
`Result` line, so the DigestInfo prefix for SHA-224 is exercised through the digest-level API.
Standard library only.
"""
import hashlib
import sys


def main() -> None:
    src, dst, scheme, sha = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    if scheme == "pkcs1":
        keep = {"SHA1", "SHA224", "SHA256", "SHA384", "SHA512"}
    else:
        keep = {"SHA1", "SHA256", "SHA384", "SHA512"}
    name = src.replace("\\", "/").split("/")[-1]
    out = [
        "# NIST CAVP FIPS 186-3 RSA SigVer vectors (%s), CAVS 11.0, generated 2011-03-02." % scheme,
        "# Source: the pyca/cryptography mirror of NIST's 186-3rsatestvectors.zip,",
        "#   vectors/cryptography_vectors/asymmetric/RSA/FIPS_186-2/%s" % name,
        "#   SHA-256 of the downloaded file: %s" % sha,
        "# Filtered by Tests/fixtures-rsa/filter.py: %sp/q/d dropped,"
        % ("SHA-224 entries dropped, " if scheme == "pss" else ""),
        "#   leading zeros of e stripped%s."
        % ("; SHA-224 entries carry Digest = SHA-224(Msg)" if scheme == "pkcs1" else ""),
    ]
    entry: dict = {}
    order: list = []

    def flush() -> None:
        if entry and entry.get("SHAAlg") in keep:
            for k in order:
                if k == "Result" and scheme == "pkcs1" and entry["SHAAlg"] == "SHA224":
                    digest = hashlib.sha224(bytes.fromhex(entry["Msg"])).hexdigest()
                    out.append("Digest = %s" % digest)
                out.append("%s = %s" % (k, entry[k]))
            out.append("")
        entry.clear()
        order.clear()

    with open(src, encoding="ascii") as f:
        lines = f.read().splitlines()
    for ln in lines:
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        if s.startswith("[mod"):
            flush()
            out.append("")
            out.append(s)
            continue
        k, _, v = s.partition(" = ")
        if k in ("p", "q", "d"):
            continue
        if k == "n":
            flush()
            out.append("n = " + v)
            out.append("")
            continue
        if k == "SHAAlg":
            flush()
        if k == "e":
            v = v.lstrip("0") or "0"
        entry[k] = v
        order.append(k)
    flush()
    with open(dst, "w", encoding="ascii") as f:
        f.write("\n".join(out).strip("\n") + "\n")


if __name__ == "__main__":
    main()
