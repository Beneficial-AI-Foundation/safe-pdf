"""Filter ECDSA test vectors for `Tests/Ecdsa.lean` (task 14.4).

Usage:
  python3 -I filter.py cavp SRC DST SHA256-OF-SRC
      NIST CAVP FIPS 186-3 ECDSA `SigVer.rsp`: keeps the sections [P-256,SHA-256|384|512] and
      [P-384,SHA-256|384|512] (the curves and hashes of task 14.4; SHA-1 is task 14.2's,
      SHA-224 has no implementation here), dropping comments.
  python3 -I filter.py wycheproof DST SRC1 SHA1 [SRC2 SHA2 ...]
      Wycheproof `ecdsa_*_test.json` / `ecdsa_*_p1363_test.json` (EcdsaVerify /
      EcdsaP1363Verify) files, written as one compact text file:
        F <file name> <sha256 of the downloaded file>
        G <curve> <hash> <der|p1363> <uncompressed public key hex>
        T <tcId> <valid|invalid> <msg hex or -> <sig hex or ->
      ('-' stands for an empty hex string.)

Standard library only; reads the downloaded files as data.
"""
import json
import sys

CURVES = {"secp256r1": "P-256", "secp384r1": "P-384"}
KEEP_CAVP = {"[P-%d,SHA-%d]" % (c, h) for c in (256, 384) for h in (256, 384, 512)}


def cavp(src: str, dst: str, sha: str) -> None:
    out = [
        "# NIST CAVP FIPS 186-3 ECDSA SigVer vectors, CAVS 11.0.",
        "# Source: the pyca/cryptography mirror of NIST's 186-3ecdsatestvectors.zip,",
        "#   vectors/cryptography_vectors/asymmetric/ECDSA/FIPS_186-3/SigVer.rsp",
        "#   SHA-256 of the downloaded file: %s" % sha,
        "# Filtered by Tests/fixtures-ecdsa/filter.py: only [P-256|P-384, SHA-256|384|512].",
    ]
    keep = False
    with open(src, encoding="ascii") as f:
        for ln in f.read().splitlines():
            s = ln.strip()
            if s.startswith("#"):
                continue
            if s.startswith("["):
                keep = s in KEEP_CAVP
                if keep:
                    out.append("")
                    out.append(s)
                continue
            if not keep:
                continue
            if not s:
                if out[-1] != "":
                    out.append("")
                continue
            out.append(s)
    with open(dst, "w", encoding="ascii") as f:
        f.write("\n".join(out).strip("\n") + "\n")


def wycheproof(dst: str, pairs: list) -> None:
    out = [
        "# Wycheproof ECDSA verification vectors (C2SP/wycheproof, testvectors_v1),",
        "# compacted by Tests/fixtures-ecdsa/filter.py. Line kinds:",
        "#   F <file> <SHA-256 of the downloaded file>",
        "#   G <curve> <hash> <der|p1363> <uncompressed public key>",
        "#   T <tcId> <valid|invalid> <msg hex or -> <sig hex or ->",
    ]
    for src, sha in pairs:
        with open(src, encoding="utf-8") as f:
            d = json.load(f)
        out.append("F %s %s" % (src.replace("\\", "/").split("/")[-1], sha))
        for g in d["testGroups"]:
            kind = {"EcdsaVerify": "der", "EcdsaP1363Verify": "p1363"}[g["type"]]
            curve = CURVES[g["publicKey"]["curve"]]
            out.append("G %s %s %s %s" % (curve, g["sha"], kind, g["publicKey"]["uncompressed"]))
            for t in g["tests"]:
                if t["result"] not in ("valid", "invalid"):
                    raise SystemExit("unexpected result %r" % t["result"])
                out.append("T %d %s %s %s" % (t["tcId"], t["result"], t["msg"] or "-",
                                              t["sig"] or "-"))
    with open(dst, "w", encoding="ascii") as f:
        f.write("\n".join(out) + "\n")


def main() -> None:
    if sys.argv[1] == "cavp":
        cavp(sys.argv[2], sys.argv[3], sys.argv[4])
    elif sys.argv[1] == "wycheproof":
        rest = sys.argv[3:]
        wycheproof(sys.argv[2], [(rest[i], rest[i + 1]) for i in range(0, len(rest), 2)])
    else:
        raise SystemExit("usage: filter.py cavp|wycheproof ...")


if __name__ == "__main__":
    main()
