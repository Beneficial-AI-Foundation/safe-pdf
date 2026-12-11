#!/usr/bin/env python3
"""Signed PDFs: corpus survey, signature differential, golden verdicts (task 14.12).

Stdlib only; run as `python3 -I scripts/corpus/signed.py COMMAND ...`. Plan.md §6 Phase 14,
M14 (1): "on the signed corpus every verdict agrees with `pdfsig`/OpenSSL (recorded trust-set
differences aside)". Every external tool is optional: a missing tool is a skip, never a failure.

Commands
--------
survey [--corpus DIR] [--json]
    Lists the signature fields (`/FT /Sig`) of every PDF in DIR (default
    <repo>/corpus/files): signed (`/V` present, a `/ByteRange`) or empty. Objects are read from
    `qpdf --qdf --object-streams=disable --decrypt` output when qpdf exists (so fields inside
    compressed object streams and encrypted files are found), else from the raw bytes; the
    `pdfsig` count is shown beside it. Read-only on DIR (temporary copies go to a temp dir).

compare FILE... [--anchors CERT[,CERT...]] [--now UNIX] [--json] [--quiet]
    Per signature (matched across tools by its ByteRange), compares our verdict (the
    inspector's `signatures` view, `--json`) with
      * OpenSSL — integrity: `openssl cms -verify -noverify -binary -inform DER -content
        <covered bytes>` on the DER `/Contents` read at the ByteRange gap (adbe.pkcs7.sha1:
        without `-content`, the encapsulated content must be SHA-1 of the covered bytes;
        adbe.x509.rsa_sha1: `openssl pkeyutl -verifyrecover` with the `/Cert` key, the
        recovered DigestInfo must be that of SHA-1/256/384/512 of the covered bytes);
        trust: the same verify with `-CAfile <anchors> -no-CApath -no-CAstore -attime NOW
        -purpose any` (x509.rsa_sha1: `openssl verify` with the same options);
      * NSS — trust: `vfychain -pp -u 4 -b <NOW> SIGNER [BAG...] -t ANCHOR...` (PKIX, usage
        "email signer", explicit anchors only, no database, no revocation fetching);
      * pdfsig — integrity ("Signature Validation"), "Total document signed" against our
        coverage, and trust ("Certificate Validation") from a fresh NSS database holding
        exactly the anchors (`certutil -A -t C,C,C`; `-nssdir`, `-no-ocsp`). pdfsig judges
        validity at the wall clock, not at NOW.
    Agreement rules: integrity (digest + signature) must agree with every tool that gives a
    definite answer; coverage must agree with pdfsig (whole document iff the ByteRange ends
    at the end of the file); trust (`trusted` or not) must agree with OpenSSL and NSS when
    integrity holds on both sides. Anchors are passed identically to each tool (same files,
    same time) — trust policy still differs (EKU/keyUsage rules, see docs/corpus.md), and
    such cases are reported, not hidden. A difference with a documented cause is `KNOWN`
    (rule id and reason printed, see `KNOWN` below); anything else is `DISAGREE`, exit 1.
    Defaults: no anchors; NOW = the current time.

corpus [--corpus DIR] [--anchors ...] [--now UNIX] [--quiet]
    `survey`, then `compare` on every file with a signed form field.

golden DIR [--update] [--anchors ...] [--now UNIX]
    For every DIR/*.pdf compares the inspector's text `signatures` view (anchors default
    DIR/root.der, NOW default 1796472000 = 2026-12-05 12:00:00Z) with DIR/NAME.pdf.expected;
    `--update` rewrites them. Exit 1 on a mismatch or a missing file.

Common options: --inspector PATH (default <repo>/.lake/build/bin/inspect).
"""
import argparse
import datetime
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
INSPECT = os.path.join(ROOT, ".lake", "build", "bin", "inspect")
GOLDEN_NOW = 1796472000
PDFSIG_CLOCK_SLACK = 30 * 86400  # seconds between NOW and the wall clock for pdfsig trust
TIMEOUT = 60


def have(tool):
    return shutil.which(tool) is not None


def runp(args, env=None, timeout=TIMEOUT):
    try:
        return subprocess.run(args, capture_output=True, env=env, timeout=timeout)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(args, 124, b"", b"timeout")


# ---------------------------------------------------------------------------------------
# Raw PDF helpers (enough for signature dictionaries; never a general parser)

BR_RE = re.compile(rb"/ByteRange\s*\[\s*(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s*\]")
OBJ_RE = re.compile(rb"(?m)^\s*(\d+)\s+(\d+)\s+obj\b")


def enclosing(data, i):
    """The bytes of the indirect object around offset i (from its `obj` to `endobj`)."""
    s = data.rfind(b" obj", 0, i)
    s = 0 if s < 0 else s
    e = data.find(b"endobj", i)
    e = len(data) if e < 0 else e
    return data[s:e]


def name_after(text, key):
    m = re.search(rb"/" + key + rb"\s*/([^\s/<>\[\]()]+)", text)
    return m.group(1).decode("latin-1") if m else None


def hex_strings(text):
    return [bytes.fromhex(re.sub(rb"\s", b"", h).decode() + ("0" if len(re.sub(rb"\s", b"", h)) % 2 else ""))
            for h in re.findall(rb"<([0-9A-Fa-f\s]*)>", text)]


def cert_strings(text):
    """The `/Cert` value: a hex string or an array of hex strings (literal strings are not
    decoded here)."""
    m = re.search(rb"/Cert\s*(\[[^\]]*\]|<[0-9A-Fa-f\s]*>)", text)
    return hex_strings(m.group(1)) if m else []


def der_len(b):
    """Total length of the DER value at the start of b, or None."""
    if len(b) < 2:
        return None
    n = b[1]
    if n < 0x80:
        return 2 + n
    k = n & 0x7F
    if k == 0 or k > 4 or len(b) < 2 + k:
        return None
    return 2 + k + int.from_bytes(b[2:2 + k], "big")


def raw_signatures(data):
    """[(z, a, b, c, subfilter, contents DER or None, certs, kind)] for every ByteRange in the raw
    bytes (signature dictionaries in object streams are not found here)."""
    out = []
    for m in BR_RE.finditer(data):
        z, a, b, c = (int(x) for x in m.groups())
        text = enclosing(data, m.start())
        der = None
        if z == 0 and 0 <= a < b <= len(data) and data[a:a + 1] == b"<" and data[b - 1:b] == b">":
            try:
                raw = bytes.fromhex(re.sub(rb"\s", b"", data[a + 1:b - 1]).decode())
                n = der_len(raw)
                der = raw[:n] if n and n <= len(raw) else None
            except ValueError:
                der = None
        # a usage-rights signature sits in the catalog's /Perms (/UR3), not in a form field
        kind = "UR3" if re.search(rb"/TransformMethod\s*/UR3?\b", text) else "field"
        out.append((z, a, b, c, name_after(text, rb"SubFilter"), der, cert_strings(text), kind))
    return out


# ---------------------------------------------------------------------------------------
# survey

def qdf_copy(path, tmp):
    out = os.path.join(tmp, "qdf.pdf")
    r = runp(["qpdf", "--qdf", "--object-streams=disable", "--decrypt", path, out])
    # qpdf exits 3 on warnings with output written
    return out if r.returncode in (0, 3) and os.path.exists(out) else None


def fields_of(data):
    """Signature fields in (uncompressed) PDF bytes: [(obj, name, signed, has ByteRange)]."""
    objs = {}
    starts = [(m.start(), int(m.group(1))) for m in OBJ_RE.finditer(data)]
    for k, (s, num) in enumerate(starts):
        e = starts[k + 1][0] if k + 1 < len(starts) else len(data)
        objs[num] = data[s:e]
    out = []
    for num, text in objs.items():
        if not re.search(rb"/FT\s*/Sig\b", text):
            continue
        m = re.search(rb"/T\s*\(([^)]*)\)", text)
        name = m.group(1).decode("latin-1") if m else None
        v = re.search(rb"/V\s*(\d+)\s+\d+\s+R", text)
        signed = False
        if v:
            signed = BR_RE.search(objs.get(int(v.group(1)), b"")) is not None
        elif re.search(rb"/V\s*<<", text):
            signed = BR_RE.search(text) is not None
        out.append((num, name, bool(v) or b"/V" in text, signed))
    return out


def pdfsig_count(path, tmp):
    if not have("pdfsig"):
        return None
    db = nss_db(tmp, [])
    args = ["pdfsig", "-nocert"] + (["-nssdir", db] if db else []) + [path]
    r = runp(args)
    return len(re.findall(rb"^Signature #\d+:", r.stdout, re.M))


def survey(a):
    d = a.corpus or os.path.join(ROOT, "corpus", "files")
    if not os.path.isdir(d):
        print(f"signed.py survey: {d} not found, skipped")
        return 0
    files = sorted(glob.glob(os.path.join(d, "*.pdf")))
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        for f in files:
            src = qdf_copy(f, tmp) if have("qpdf") else None
            data = open(src or f, "rb").read()
            fl = fields_of(data)
            orig = open(f, "rb").read()
            raw = raw_signatures(orig)
            others = []
            for sig in raw:
                if sig[7] == "field":
                    continue
                z, a_, b_, c_ = sig[:4]
                ok = z == 0 and 0 <= a_ <= b_ and c_ >= 0
                oss = openssl_check(tmp, sig, orig[:a_] + orig[b_:b_ + c_], None, int(time.time())) \
                    if ok else {"integrity": "n/a", "why": "bad ByteRange"}
                others.append({"kind": sig[7], "subFilter": sig[4], "byteRange": list(sig[:4]),
                               "wholeFile": b_ + c_ == len(orig),
                               "openssl": oss["integrity"], "why": oss["why"]})
            rows.append({"file": os.path.basename(f), "via": "qpdf" if src else "raw",
                         "fields": len(fl), "signed": sum(1 for x in fl if x[3]),
                         "empty": [x[1] for x in fl if not x[3]],
                         "byteRanges": len(raw), "pdfsig": pdfsig_count(f, tmp),
                         "nonField": others})
    a.rows, a.corpus_dir = rows, d
    if a.json:
        print(json.dumps(rows, indent=1))
        return 0
    print(f"survey: {len(rows)} files in {d}; {sum(1 for r in rows if r['fields'])} with "
          f"signature fields, {sum(1 for r in rows if r['signed'])} with signed fields, "
          f"{sum(1 for r in rows if r['nonField'])} with signatures outside the form fields")
    for r in rows:
        if not (r["fields"] or r["byteRanges"] or r["pdfsig"]):
            continue
        print(f"  {r['file']}: {r['fields']} signature field(s) ({r['via']}), {r['signed']} "
              f"signed, raw /ByteRange {r['byteRanges']}, pdfsig {r['pdfsig']}"
              + (f"; empty: {', '.join(str(x) for x in r['empty'])}" if r["empty"] else ""))
        for o in r["nonField"]:
            print(f"    not a form field: {o['kind']} {o['subFilter']} ByteRange {o['byteRange']}"
                  f"{' (whole file)' if o['wholeFile'] else ''}; openssl integrity {o['openssl']}"
                  + (f" ({o['why']})" if o["why"] else ""))
    return 0


# ---------------------------------------------------------------------------------------
# Tools

def nss_db(tmp, anchors):
    """A fresh NSS database holding exactly `anchors` (trusted C,C,C), or None."""
    if not have("certutil"):
        return None
    db = tempfile.mkdtemp(prefix="nss", dir=tmp)
    if runp(["certutil", "-N", "-d", "sql:" + db, "--empty-password"]).returncode != 0:
        return None
    for k, der in enumerate(anchors):
        p = os.path.join(db, f"a{k}.der")
        open(p, "wb").write(der)
        runp(["certutil", "-A", "-d", "sql:" + db, "-n", f"anchor{k}", "-t", "C,C,C", "-i", p])
    return db


def certs_of_file(path):
    data = open(path, "rb").read()
    if b"-----BEGIN CERTIFICATE-----" in data:
        import base64
        out = []
        for blk in data.split(b"-----BEGIN CERTIFICATE-----")[1:]:
            out.append(base64.b64decode(blk.split(b"-----END CERTIFICATE-----")[0]))
        return out
    return [data]


def pem(ders):
    import base64
    out = []
    for d in ders:
        b = base64.b64encode(d).decode()
        out.append("-----BEGIN CERTIFICATE-----\n" +
                   "\n".join(b[i:i + 64] for i in range(0, len(b), 64)) +
                   "\n-----END CERTIFICATE-----\n")
    return "".join(out)


def pem_certs(text):
    import base64
    return [base64.b64decode(blk.split("-----END CERTIFICATE-----")[0])
            for blk in text.split("-----BEGIN CERTIFICATE-----")[1:]]


def ossl_err(r):
    lines = [l for l in r.stderr.decode(errors="replace").splitlines() if l.strip()]
    return lines[-1][:160] if lines else f"exit {r.returncode}"


def ossl_verify_err(r):
    """OpenSSL's certificate verification reason (`Verify error: ...` / `error N at depth`),
    else the last stderr line."""
    text = r.stderr.decode(errors="replace") + r.stdout.decode(errors="replace")
    m = re.search(r"Verify error: ?([^\n]*)", text) or re.search(r"error \d+ at \d+ depth "
                                                                   r"lookup: ?([^\n]*)", text)
    return m.group(1).strip()[:160] if m else ossl_err(r)


DIGEST_INFO = {  # DER prefix of DigestInfo for each hash (RFC 8017 §9.2 note 1)
    "sha1": bytes.fromhex("3021300906052b0e03021a05000414"),
    "sha256": bytes.fromhex("3031300d060960864801650304020105000420"),
    "sha384": bytes.fromhex("3041300d060960864801650304020205000430"),
    "sha512": bytes.fromhex("3051300d060960864801650304020305000440"),
}


def openssl_check(tmp, sig, cov, anchors_pem, now):
    """{'integrity': ok|bad|n/a, 'trust': trusted|untrusted|n/a, 'why': ..., 'signer': DER,
    'bag': [DER]}."""
    _z, a, b, c, sf, der, certs = sig[:7]
    res = {"integrity": "n/a", "trust": "n/a", "why": "", "signer": None, "bag": []}
    if not have("openssl"):
        res["why"] = "openssl missing"
        return res
    if der is None:
        res["why"] = "no DER /Contents at the ByteRange gap"
        return res
    sp, cp = os.path.join(tmp, "s.der"), os.path.join(tmp, "cov.bin")
    open(sp, "wb").write(der)
    open(cp, "wb").write(cov)
    if sf == "adbe.x509.rsa_sha1":
        if not certs or der[:1] != b"\x04":
            res["why"] = "no /Cert or not an OCTET STRING"
            return res
        n = der_len(der)
        # the OCTET STRING content: skip tag and length octets
        k = 2 if der[1] < 0x80 else 2 + (der[1] & 0x7F)
        open(os.path.join(tmp, "raw.sig"), "wb").write(der[k:n])
        lp = os.path.join(tmp, "leaf.der")
        open(lp, "wb").write(certs[0])
        r = runp(["openssl", "x509", "-inform", "DER", "-in", lp, "-pubkey", "-noout"])
        open(os.path.join(tmp, "pub.pem"), "wb").write(r.stdout)
        r = runp(["openssl", "pkeyutl", "-verifyrecover", "-pubin", "-inkey",
                  os.path.join(tmp, "pub.pem"), "-in", os.path.join(tmp, "raw.sig")])
        di = r.stdout if r.returncode == 0 else b""
        ok = any(di == pre + hashlib.new(h, cov).digest() for h, pre in DIGEST_INFO.items())
        res["integrity"] = "ok" if ok else "bad"
        res["why"] = "" if ok else ("recovered DigestInfo does not match" if di else ossl_err(r))
        res["signer"], res["bag"] = certs[0], certs
        if ok and anchors_pem:
            up = os.path.join(tmp, "bag.pem")
            open(up, "w").write(pem(certs[1:]))
            open(os.path.join(tmp, "leaf.pem"), "w").write(pem(certs[:1]))
            args = ["openssl", "verify", "-no-CApath", "-no-CAstore", "-CAfile", anchors_pem,
                    "-attime", str(now), "-purpose", "any"]
            if len(certs) > 1:
                args += ["-untrusted", up]
            r = runp(args + [os.path.join(tmp, "leaf.pem")])
            res["trust"] = "trusted" if r.returncode == 0 else "untrusted"
            res["trustWhy"] = "" if r.returncode == 0 else ossl_verify_err(r)
        elif ok:
            res["trust"] = "untrusted"
            res["trustWhy"] = "no anchors"
        return res
    if sf not in ("adbe.pkcs7.detached", "ETSI.CAdES.detached", "adbe.pkcs7.sha1"):
        res["integrity"] = "unverified"
        res["why"] = f"SubFilter {sf} is not checked with openssl"
        return res
    legacy = sf == "adbe.pkcs7.sha1"
    out, signer = os.path.join(tmp, "out.bin"), os.path.join(tmp, "signer.pem")
    base = ["openssl", "cms", "-verify", "-binary", "-inform", "DER", "-in", sp, "-out", out]
    if not legacy:
        base += ["-content", cp]
    for f in (out, signer):
        if os.path.exists(f):
            os.remove(f)
    r = runp(base + ["-noverify", "-signer", signer])
    ok = r.returncode == 0
    if ok and legacy:
        ok = open(out, "rb").read() == hashlib.sha1(cov).digest()
        res["why"] = "" if ok else "encapsulated content is not SHA-1 of the covered bytes"
    elif not ok:
        res["why"] = ossl_err(r)
    res["integrity"] = "ok" if ok else "bad"
    if os.path.exists(signer):
        s = pem_certs(open(signer).read())
        res["signer"] = s[0] if s else None
    r2 = runp(["openssl", "pkcs7", "-inform", "DER", "-in", sp, "-print_certs"])
    res["bag"] = pem_certs(r2.stdout.decode(errors="replace")) if r2.returncode == 0 else []
    if ok:
        if anchors_pem:
            r = runp(base + ["-no-CApath", "-no-CAstore", "-CAfile", anchors_pem, "-attime",
                             str(now), "-purpose", "any"])
            res["trust"] = "trusted" if r.returncode == 0 else "untrusted"
            res["trustWhy"] = "" if r.returncode == 0 else ossl_verify_err(r)
        else:
            res["trust"] = "untrusted"
            res["trustWhy"] = "no anchors"
    return res


def cert_valid_at(tmp, der, now):
    """Whether the certificate's validity period contains NOW (None if unknown)."""
    if der is None or not have("openssl"):
        return None
    p = os.path.join(tmp, "valid.der")
    open(p, "wb").write(der)
    r = runp(["openssl", "x509", "-inform", "DER", "-in", p, "-noout", "-startdate", "-enddate"])
    try:
        kv = dict(l.split("=", 1) for l in r.stdout.decode().splitlines() if "=" in l)
        t = [datetime.datetime.strptime(" ".join(kv[k].split()), "%b %d %H:%M:%S %Y %Z")
             .replace(tzinfo=datetime.timezone.utc).timestamp() for k in ("notBefore", "notAfter")]
    except (KeyError, ValueError):
        return None
    return t[0] <= now <= t[1]


def nss_trust(tmp, signer, bag, anchors, now):
    if not have("vfychain") or signer is None:
        return "n/a", "vfychain missing" if signer is not None else "no signer certificate"
    if not anchors:
        return "untrusted", "no anchors"
    t = datetime.datetime.fromtimestamp(now, datetime.timezone.utc)
    args = ["vfychain", "-pp", "-u", "4", "-b", t.strftime("%y%m%d%H%MZ")]
    lp = os.path.join(tmp, "v-leaf.der")
    open(lp, "wb").write(signer)
    args.append(lp)
    for k, c in enumerate(x for x in bag if x != signer):
        p = os.path.join(tmp, f"v-bag{k}.der")
        open(p, "wb").write(c)
        args.append(p)
    for k, c in enumerate(anchors):
        p = os.path.join(tmp, f"v-anchor{k}.der")
        open(p, "wb").write(c)
        args += ["-t", p]
    r = runp(args)
    if r.returncode == 0:
        return "trusted", ""
    m = re.findall(r"ERROR (-\d+): ([^\n]*)", (r.stdout + r.stderr).decode(errors="replace"))
    return "untrusted", "; ".join(f"{e} {t}" for e, t in m)[:160] or ossl_err(r)


PDFSIG_INTEGRITY = {"Signature is Valid.": "ok", "Digest Mismatch.": "bad",
                    "Signature is Invalid.": "bad",
                    "Signature has not yet been verified.": "unverified",
                    "Unknown Validation Failure.": "bad",
                    "Document isn't signed or corrupted data.": "bad"}
PDFSIG_TRUST = {"Certificate is Trusted.": "trusted",
                "Certificate issuer isn't Trusted.": "untrusted",
                "Certificate issuer is unknown.": "untrusted",
                "Certificate has Expired": "untrusted",
                "Certificate has been Revoked.": "untrusted",
                "Unknown issue with Certificate or corrupted data.": "unknown-issue"}


def pdfsig_run(tmp, path, anchors):
    """{(a, b, b + c): {...}} parsed from pdfsig's report; None when pdfsig is missing."""
    if not have("pdfsig"):
        return None
    db = nss_db(tmp, anchors)
    args = ["pdfsig", "-no-ocsp"] + (["-nssdir", db] if db else ["-nocert"]) + [path]
    r = runp(args)
    out = {}
    for blk in re.split(r"(?m)^Signature #\d+:\n", r.stdout.decode(errors="replace"))[1:]:
        kv = {}
        for line in blk.splitlines():
            m = re.match(r"\s*- ([^:]+): (.*)$", line)
            if m:
                kv[m.group(1).strip()] = m.group(2).strip()
            elif line.strip().startswith("- "):
                kv[line.strip()[2:]] = True
        m = re.match(r"\[(\d+) - (\d+)\], \[(\d+) - (\d+)\]", kv.get("Signed Ranges", ""))
        if not m:
            continue
        z, a, b, e = (int(x) for x in m.groups())
        out[(a, b, e)] = {
            "type": kv.get("Signature Type"), "hash": kv.get("Signing Hash Algorithm"),
            "total": True if "Total document signed" in kv else
                     (False if "Not total document signed" in kv else None),
            "validation": kv.get("Signature Validation"),
            "certificate": kv.get("Certificate Validation"),
            "integrity": PDFSIG_INTEGRITY.get(kv.get("Signature Validation"), "n/a"),
            "trust": PDFSIG_TRUST.get(kv.get("Certificate Validation"), "n/a") if db else "n/a"}
    return out


def anchor_args(anchor_files):
    """The inspector's `--anchor=FILE` options (task 14.12b; was SAFEPDF_ANCHORS)."""
    return [f"--anchor={x}" for x in anchor_files if x]


def ours_run(path, anchor_files, now, inspector):
    env = dict(os.environ, SAFEPDF_NOW=str(now))
    r = runp([inspector, "--json", *anchor_args(anchor_files), "--view", "signatures", path],
             env=env)
    lines = [json.loads(l) for l in r.stdout.decode().splitlines() if l.strip()]
    sigs = [l for l in lines if "index" in l]
    tail = [l for l in lines if "index" not in l]
    return sigs, (tail[-1] if tail else {"error": r.stderr.decode(errors="replace")[:200]})


def ours_integrity(v):
    """`ok`, `bad`, `unsupported`, or `refused` (a ByteRange flaw: no cryptography ran)."""
    if v.get("byteRangeFlaw"):
        return "refused"
    if v["digest"] == "mismatch" or v["signature"].startswith("invalid") or \
            v["cms"].startswith("invalid") or v["keyMatch"] == "different" or \
            v["ess"].startswith("mismatch"):
        return "bad"
    if v["digest"] in ("ok", "in signature (no signed attributes)") and v["signature"] == "ok" \
            and v["cms"] == "ok":
        return "ok"
    return "unsupported"


# ---------------------------------------------------------------------------------------
# Known differences: documented causes (docs/corpus.md "Signed PDFs"). Each rule gets the
# per-signature record and the aspect/tool; it returns True when it explains the difference.

KNOWN = [
    ("pdfsig-pkcs7sha1-digest",
     "pdfsig checks adbe.pkcs7.sha1's encapsulated digest with the SignerInfo's digest "
     "algorithm instead of SHA-1 (ISO 32000-1 12.8.3.3.1 fixes SHA-1); OpenSSL and we agree",
     lambda r, aspect, tool: tool == "pdfsig" and aspect == "integrity" and
     r["subFilter"] == "adbe.pkcs7.sha1" and (r["pdfsig"] or {}).get("hash") not in ("SHA1", "SHA-1")
     and r["openssl"]["integrity"] == "ok"),
    ("pdfsig-unverified-subfilter",
     "pdfsig does not verify adbe.x509.rsa_sha1 or ETSI.RFC3161 ('Signature Type: unknown', "
     "'Signature has not yet been verified'); for adbe.x509.rsa_sha1 OpenSSL checks the "
     "PKCS#1 DigestInfo instead",
     lambda r, aspect, tool: tool == "pdfsig" and aspect == "integrity" and
     (r["pdfsig"] or {}).get("integrity") == "unverified" and
     r["subFilter"] not in ("adbe.pkcs7.detached", "ETSI.CAdES.detached", "adbe.pkcs7.sha1")),
    ("pdfsig-stale-nss-error",
     "pdfsig 25.03 reads NSS's PORT_GetError() after CERT_PKIXVerifyCert even when it "
     "returned SECSuccess, so a stale error (seen: -8157 SEC_ERROR_EXTENSION_NOT_FOUND, gdb) "
     "turns a good chain into 'Unknown issue with Certificate'; NSS's own vfychain -pp (same "
     "anchors, same usage) agrees with us",
     lambda r, aspect, tool: tool == "pdfsig" and aspect == "trust" and
     (r["pdfsig"] or {}).get("trust") == "unknown-issue" and r["nss"]["trust"] != "n/a" and
     r["nss"]["trust"] == ("trusted" if r["ours"].get("chain") == "trusted" else "untrusted")),
    ("ours-structure-stricter",
     "we refuse the ByteRange before any cryptography (14.7: exactly [0 a b c], the gap exactly "
     "the /Contents string, within the file); the other tool verifies the declared ranges",
     lambda r, aspect, tool: aspect == "integrity" and ours_integrity(r["ours"]) == "refused"),
    ("reason-order",
     "the signer certificate is both outside its validity period and without a path to an "
     "anchor: chain building reports the missing issuer first, the other tool the expiry",
     lambda r, aspect, tool: aspect == "trust-reason" and r["signerValid"] is False and
     r["ours"].get("chain") == "incomplete"),
    ("ours-unsupported-subfilter",
     "SubFilters outside 14.6's four (e.g. ETSI.RFC3161 document timestamps) are reported "
     "unsupported by design; no tool here verifies them",
     lambda r, aspect, tool: r["ours"]["summary"] == "unsupported" and
     r[tool].get("integrity") == "unverified" and
     r["subFilter"] not in ("adbe.pkcs7.detached", "ETSI.CAdES.detached", "adbe.pkcs7.sha1",
                            "adbe.x509.rsa_sha1")),
]


def known(r, aspect, tool):
    for rid, why, pred in KNOWN:
        try:
            if pred(r, aspect, tool):
                return rid, why
        except (KeyError, TypeError):
            pass
    return None


def compare_file(path, anchor_files, anchors, anchors_pem, now, inspector, tmp):
    """Per-signature records. Our verdicts are matched to the raw signature dictionaries and to
    pdfsig's entries by ByteRange; a verdict without one (a ByteRange flaw: we do not report
    the values) is paired with the one remaining raw/pdfsig signature when exactly one of each
    is left. Returns (records, the view's final line, pdfsig keys matched to no verdict)."""
    data = open(path, "rb").read()
    ours, tail = ours_run(path, anchor_files, now, inspector)
    raw = {s[:4]: s for s in raw_signatures(data)}
    ps = pdfsig_run(tmp, path, anchors)
    pkeys = dict(ps or {})

    def pkey(k):
        return (k[0] + k[1], k[2], k[2] + k[3])

    keys = {}
    for v in ours:
        br = v.get("byteRange")
        if br:
            keys[v["index"]] = tuple(br)
    left_raw = [k for k in raw if k not in keys.values()]
    left_ours = [v["index"] for v in ours if v["index"] not in keys]
    if len(left_ours) == 1 and len(left_raw) == 1:
        keys[left_ours[0]] = left_raw[0]
    recs = []
    for v in ours:
        key = keys.get(v["index"])
        sig = raw.get(key) if key else None
        ok_range = key is not None and key[0] == 0 and 0 <= key[1] <= key[2] and key[3] >= 0
        cov = data[:key[1]] + data[key[2]:key[2] + key[3]] if ok_range else b""
        if sig and ok_range:
            oss = openssl_check(tmp, sig, cov, anchors_pem, now)
        else:
            oss = {"integrity": "n/a", "trust": "n/a", "signer": None, "bag": [],
                   "why": "no usable ByteRange in the raw bytes"}
        nt, nwhy = nss_trust(tmp, oss["signer"], oss["bag"], anchors, now) \
            if oss["integrity"] == "ok" else ("n/a", "integrity not ok")
        p = pkeys.pop(pkey(key), None) if key else None
        recs.append({"file": os.path.relpath(path, ROOT) if path.startswith(ROOT) else path,
                     "index": v["index"], "field": v.get("field"), "byteRange": v.get("byteRange"),
                     "rawByteRange": key, "subFilter": v.get("subFilter") or (sig[4] if sig else None),
                     "ours": v, "openssl": oss, "nss": {"trust": nt, "why": nwhy}, "pdfsig": p,
                     "pdfsigClock": abs(now - time.time()) <= PDFSIG_CLOCK_SLACK,
                     "signerValid": cert_valid_at(tmp, oss["signer"], now)})
    return recs, tail, list(pkeys)


def reason_class(why):
    """`expired`, `no-path` or `other` from an OpenSSL or vfychain message."""
    w = why.lower()
    if "expired" in w or "not yet valid" in w or "-8181" in w or "-8162" in w:
        return "expired"
    if ("no anchors" in w or "unable to get local issuer" in w or "unable to get issuer" in w
            or "self-signed certificate" in w or "self signed certificate" in w
            or "-8179" in w or "-8172" in w):
        return "no-path"
    return "other"


def judge(r):
    """[(aspect, tool, ours, theirs, status, note)]; status agree|known|disagree|skip."""
    out = []
    oi = ours_integrity(r["ours"])
    chain = r["ours"].get("chain")
    ot = "trusted" if chain == "trusted" else "untrusted"

    def add(aspect, tool, mine, theirs):
        if theirs == "n/a" or mine == "n/a":
            out.append((aspect, tool, mine, theirs, "skip", ""))
        elif mine == theirs or (mine == "refused" and theirs == "bad"):
            out.append((aspect, tool, mine, theirs, "agree", ""))
        else:
            k = known(r, aspect, tool)
            out.append((aspect, tool, mine, theirs, "known" if k else "disagree",
                        f"{k[0]}: {k[1]}" if k else ""))

    add("integrity", "openssl", oi, r["openssl"]["integrity"])
    p = r["pdfsig"]
    add("integrity", "pdfsig", oi, p["integrity"] if p else "n/a")
    if p and oi == "ok" and p["integrity"] == "ok" and p["total"] is not None and \
            r["ours"].get("coverage") and "covered" in r["ours"]["coverage"]:
        c = r["ours"]["coverage"]
        add("whole-document", "pdfsig", "yes" if c["covered"] == c["sections"] else "no",
            "yes" if p["total"] else "no")
    if oi == "ok":
        add("trust", "openssl", ot, r["openssl"]["trust"])
        add("trust", "nss", ot, r["nss"]["trust"])
        # why not trusted: expired / no path to an anchor / other, when both say untrusted
        if ot == "untrusted":
            mine = {"expired": "expired", "incomplete": "no-path"}.get(chain or "", "other")
            if r["openssl"]["trust"] == "untrusted":
                add("trust-reason", "openssl", mine, reason_class(r["openssl"].get("trustWhy", "")))
            if r["nss"]["trust"] == "untrusted":
                add("trust-reason", "nss", mine, reason_class(r["nss"]["why"]))
        # pdfsig judges certificates at the wall clock: compared only when NOW is close to it
        if p and p["integrity"] == "ok" and r["pdfsigClock"]:
            add("trust", "pdfsig", ot, p["trust"])
    return out


def compare(a):
    inspector = a.inspector
    if not os.path.exists(inspector):
        print(f"signed.py compare: inspector not built ({inspector}), skipped")
        return 0
    anchor_files = [x for x in (a.anchors or "").split(",") if x]
    anchors = [c for f in anchor_files for c in certs_of_file(f)]
    now = a.now if a.now is not None else int(time.time())
    tools = {t: have(t) for t in ("openssl", "pdfsig", "certutil", "vfychain", "qpdf")}
    totals = {"agree": 0, "known": 0, "disagree": 0, "skip": 0}
    results = []
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        anchors_pem = None
        if anchors:
            anchors_pem = os.path.join(tmp, "anchors.pem")
            open(anchors_pem, "w").write(pem(anchors))
        if not a.quiet and not a.json:
            print(f"compare: {len(a.files)} file(s), {len(anchors)} anchor(s), now {now}; tools: "
                  + ", ".join(f"{t} {'yes' if v else 'MISSING'}" for t, v in tools.items()))
        for f in a.files:
            recs, tail, extra = compare_file(os.path.abspath(f), anchor_files, anchors, anchors_pem,
                                             now, inspector, tmp)
            name = os.path.relpath(os.path.abspath(f), ROOT)
            if "error" in tail and not recs:
                print(f"ERROR {name}: {tail['error']}")
                bad += 1
                continue
            for k in extra:
                print(f"DISAGREE {name}: pdfsig reports a signature over {list(k)} that we "
                      f"report no verdict for")
                bad += 1
            for r in recs:
                js = judge(r)
                r["judgement"] = js
                results.append(r)
                for aspect, tool, mine, theirs, st, note in js:
                    totals[st] += 1
                    if st == "disagree":
                        bad += 1
                        print(f"DISAGREE {name} sig {r['index']} {aspect} vs {tool}: ours {mine}, "
                              f"{tool} {theirs}; ours: {r['ours']['summaryText']}; "
                              f"{tool}: {why_of(r, tool, aspect)}")
                    elif st == "known" and not a.quiet:
                        print(f"KNOWN    {name} sig {r['index']} {aspect} vs {tool}: ours {mine}, "
                              f"{tool} {theirs} ({note})")
                if not a.quiet and not a.json:
                    agreed = sum(1 for j in js if j[4] == "agree")
                    print(f"  {name} sig {r['index']} [{r['subFilter']}]: {r['ours']['summaryText']}"
                          f" -- {agreed}/{len(js)} agree")
    if a.json:
        for r in results:
            r["openssl"] = {k: v for k, v in r["openssl"].items() if k not in ("signer", "bag")}
        print(json.dumps({"totals": totals, "signatures": results}, indent=1, default=str))
    else:
        print(f"compare: {len(results)} signature(s); checks: {totals['agree']} agree, "
              f"{totals['known']} known, {totals['disagree']} disagree, {totals['skip']} skipped")
    return 1 if bad else 0


def why_of(r, tool, aspect):
    if tool == "openssl":
        return r["openssl"].get("trustWhy" if aspect.startswith("trust") else "why") or "-"
    if tool == "nss":
        return r["nss"]["why"] or "-"
    p = r["pdfsig"] or {}
    return f"{p.get('validation')} / {p.get('certificate')} / total {p.get('total')}"


# ---------------------------------------------------------------------------------------
# golden

def golden(a):
    inspector = a.inspector
    if not os.path.exists(inspector):
        print(f"signed.py golden: inspector not built ({inspector}), skipped")
        return 0
    d = a.dir
    anchors = a.anchors or os.path.join(d, "root.der")
    now = a.now if a.now is not None else GOLDEN_NOW
    env = dict(os.environ, SAFEPDF_NOW=str(now))
    anchor_opts = anchor_args(os.path.relpath(x, ROOT) for x in anchors.split(",") if x)
    bad = 0
    files = sorted(glob.glob(os.path.join(d, "*.pdf")))
    for f in files:
        rel = os.path.relpath(f, ROOT)
        r = subprocess.run([inspector, *anchor_opts, "--view", "signatures", rel],
                           capture_output=True, env=env,
                           cwd=ROOT, timeout=TIMEOUT)
        got = r.stdout.decode()
        exp_path = f + ".expected"
        if a.update:
            open(exp_path, "w").write(got)
            continue
        if not os.path.exists(exp_path):
            print(f"MISSING {rel}.expected")
            bad += 1
        elif open(exp_path).read() != got:
            print(f"MISMATCH {rel}")
            exp = open(exp_path).read().splitlines()
            for i, (x, y) in enumerate(zip(exp + [""] * len(got), got.splitlines() + [""] * len(exp))):
                if x != y:
                    print(f"  line {i + 1}: expected {x!r}\n  line {i + 1}: got      {y!r}")
                    break
            bad += 1
    for e in sorted(glob.glob(os.path.join(d, "*.pdf.expected"))):
        if not os.path.exists(e[:-len(".expected")]):
            print(f"STALE {os.path.relpath(e, ROOT)} (no PDF)")
            bad += 1
    print(f"golden: {len(files)} file(s) {'written' if a.update else 'checked'}, {bad} problem(s)")
    return 1 if bad else 0


def corpus(a):
    """`survey`, then `compare` on every file with a signed form field (or one pdfsig lists)."""
    a.json = False
    survey(a)
    files = [os.path.join(a.corpus_dir, r["file"]) for r in getattr(a, "rows", [])
             if r["signed"] or r["pdfsig"]]
    if not files:
        print("corpus: no signed form fields, nothing to compare")
        return 0
    a.files = files
    return compare(a)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--inspector", default=INSPECT)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("survey")
    s.add_argument("--corpus")
    s.add_argument("--json", action="store_true")
    c = sub.add_parser("compare")
    c.add_argument("files", nargs="+")
    c.add_argument("--anchors")
    c.add_argument("--now", type=int)
    c.add_argument("--json", action="store_true")
    c.add_argument("--quiet", action="store_true")
    g = sub.add_parser("golden")
    g.add_argument("dir")
    g.add_argument("--update", action="store_true")
    g.add_argument("--anchors")
    g.add_argument("--now", type=int)
    k = sub.add_parser("corpus")
    k.add_argument("--corpus")
    k.add_argument("--anchors")
    k.add_argument("--now", type=int)
    k.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    return {"survey": survey, "compare": compare, "golden": golden, "corpus": corpus}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
