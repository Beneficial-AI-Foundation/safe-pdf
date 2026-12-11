#!/usr/bin/env python3
"""Generate the adversarial seed PDFs (Bogk & Schoepl style malicious structure), the
long-structure files of task 13.5 and the signature attacks of task 14.13 (`sig-*.pdf` and
their trust anchor `sig-root.der`, signed in pure Python with fixed test keys: see the section
"Signature attacks" below).

Stdlib only, deterministic (no timestamps, no randomness; compression by the encoder
`zdeflate` below, so the bytes do not depend on the zlib version).
Usage (from anywhere):
    python3 -I Tests/adversarial/generate.py           # write the PDFs
    python3 -I Tests/adversarial/generate.py --check   # regenerate in memory, compare, verify
                                                       # offsets, object-stream members and
                                                       # the SHA-256 table MANIFEST

WARNING: the generated files are designed to hang or crash naive PDF readers.
Do not open them in a viewer.
"""
import hashlib
import heapq
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
HEADER = b"%PDF-1.7\n%\xe2\xe3\xcf\xd3\n"
DEEP = 100_000


def stream_obj(n, dict_inner, data, length=None):
    ln = str(len(data)) if length is None else length
    return (b"%d 0 obj\n<< %s /Length %s >>\nstream\n" % (n, dict_inner.encode(), ln.encode())
            + data + b"\nendstream\nendobj\n")


def plain_obj(n, body):
    return b"%d 0 obj\n%s\nendobj\n" % (n, body.encode() if isinstance(body, str) else body)


class Pdf:
    def __init__(self):
        self.buf = bytearray(HEADER)
        self.offs = {}

    def add(self, n, raw):
        self.offs[n] = len(self.buf)
        self.buf += raw

    def xref_table(self, size, prev=None):
        """Classic xref + trailer covering objects 0..size-1 (missing = free).
        Returns (xref_offset, position_of_prev_digits_or_None)."""
        off = len(self.buf)
        self.buf += b"xref\n0 %d\n" % size
        for i in range(size):
            if i == 0 or i not in self.offs:
                self.buf += b"0000000000 65535 f \n"
            else:
                self.buf += b"%010d 00000 n \n" % self.offs[i]
        self.buf += b"trailer\n<< /Size %d /Root 1 0 R" % size
        pos = None
        if prev is not None:
            self.buf += b" /Prev "
            pos = len(self.buf)
            self.buf += b"%010d" % prev
        self.buf += b" >>\n"
        return off, pos

    def xref_stream(self, num, size, types, root=1, flate=False):
        """Xref stream object `num`, W [1 4 2], uncompressed (no /Filter) unless `flate`
        (then /FlateDecode through the deterministic `zdeflate`).
        types: {objnum: (1, offset, 0) | (2, container, index)}; the stream itself is added."""
        off = len(self.buf)
        types = dict(types)
        types[num] = (1, off, 0)
        data = b"".join(struct.pack(">BIH", *((0, 0, 65535) if i == 0 or i not in types
                                               else types[i])) for i in range(size))
        d = "/Type /XRef /Size %d /W [1 4 2] /Root %d 0 R" % (size, root)
        if flate:
            d += " /Filter /FlateDecode"
            data = zdeflate(data)
        self.add(num, stream_obj(num, d, data))
        return off

    def patch(self, pos, value):
        self.buf[pos:pos + 10] = b"%010d" % value

    def finish(self, startxref):
        self.buf += b"startxref\n%d\n%%%%EOF\n" % startxref
        return bytes(self.buf)


def basic_objs(p, pages_kids="[3 0 R]", extra_catalog="", content=b"BT /F1 24 Tf 72 700 Td (Hello) Tj ET",
               page_extra="", resources="<< /Font << /F1 5 0 R >> >>", content_obj=None):
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R %s>>" % extra_catalog))
    p.add(2, plain_obj(2, "<< /Type /Pages /Kids %s /Count 1 >>" % pages_kids))
    p.add(3, plain_obj(3, "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 4 0 R "
                          "/Resources %s %s>>" % (resources, page_extra)))
    p.add(4, content_obj if content_obj is not None else stream_obj(4, "", content))
    p.add(5, plain_obj(5, "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>"))


def minimal_valid():
    p = Pdf()
    basic_objs(p)
    x, _ = p.xref_table(6)
    return p.finish(x)


def xref_prev_cycle():
    # Section B (earlier) /Prev -> A; section A (last, startxref) /Prev -> B.
    p = Pdf()
    basic_objs(p)
    b, bpos = p.xref_table(6, prev=0)
    # incremental update between the two sections
    p.add(5, plain_obj(5, "<< /Type /Font /Subtype /Type1 /BaseFont /Courier >>"))
    a, apos = p.xref_table(6, prev=b)
    p.patch(bpos, a)
    return p.finish(a)


def xref_prev_self():
    p = Pdf()
    basic_objs(p)
    # Prev must equal this section's own offset, known before writing it.
    off = len(p.buf)
    x, pos = p.xref_table(6, prev=off)
    assert x == off
    return p.finish(x)


def length_self_ref():
    p = Pdf()
    basic_objs(p, content_obj=stream_obj(4, "", b"BT /F1 24 Tf 72 700 Td (Hello) Tj ET", length="4 0 R"))
    x, _ = p.xref_table(6)
    return p.finish(x)


def length_mutual():
    # Stream A (obj 4): /Length 6 0 R.  Obj 6 lives in ObjStm 5, whose own /Length is 4 0 R
    # (stream A's length).  Resolving A's length needs ObjStm 5, whose decoding needs A's length.
    p = Pdf()
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R >>"))
    p.add(2, plain_obj(2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"))
    p.add(3, plain_obj(3, "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 4 0 R "
                          "/Resources << >> >>"))
    p.add(4, stream_obj(4, "", b"0 0 m 10 10 l S", length="6 0 R"))
    hdr = b"6 0 "
    p.add(5, stream_obj(5, "/Type /ObjStm /N 1 /First %d" % len(hdr), hdr + b"15", length="4 0 R"))
    types = {i: (1, p.offs[i], 0) for i in (1, 2, 3, 4, 5)}
    types[6] = (2, 5, 0)
    x = p.xref_stream(7, 8, types)
    return p.finish(x)


def pages_kids_cycle():
    p = Pdf()
    basic_objs(p, pages_kids="[3 0 R 2 0 R]")  # second kid is the root /Pages node itself
    x, _ = p.xref_table(6)
    return p.finish(x)


def xobject_recursive():
    p = Pdf()
    form = stream_obj(6, "/Type /XObject /Subtype /Form /BBox [0 0 100 100] "
                         "/Resources << /XObject << /Fm1 6 0 R >> >>", b"/Fm1 Do")
    basic_objs(p, content=b"/Fm1 Do", resources="<< /XObject << /Fm1 6 0 R >> >>")
    p.add(6, form)
    x, _ = p.xref_table(7)
    return p.finish(x)


def xobject_mutual():
    # Fm1 (6) draws Fm2 (7), which draws Fm1: mutual recursion through two forms.
    p = Pdf()
    basic_objs(p, content=b"/Fm1 Do", resources="<< /XObject << /Fm1 6 0 R >> >>")
    p.add(6, stream_obj(6, "/Type /XObject /Subtype /Form /BBox [0 0 100 100] "
                           "/Resources << /XObject << /Fm2 7 0 R >> >>", b"0 0 10 10 re f /Fm2 Do"))
    p.add(7, stream_obj(7, "/Type /XObject /Subtype /Form /BBox [0 0 100 100] "
                           "/Resources << /XObject << /Fm1 6 0 R >> >>", b"5 5 10 10 re f /Fm1 Do"))
    x, _ = p.xref_table(8)
    return p.finish(x)


FANOUT_DEPTH = 8
FANOUT_WIDTH = 16


def xobject_fanout():
    # "Billion laughs" through forms: form k (k = 0..7, objects 6..13) invokes form k+1
    # FANOUT_WIDTH times; the last form fills a rectangle. No cycle and only 8 levels (below
    # the nesting fuel), but 16^8 ≈ 4.3e9 form expansions: only a global operator budget
    # (Limits.maxOpsPerPage) stops it.
    p = Pdf()
    basic_objs(p, content=b"/F0 Do", resources="<< /XObject << /F0 6 0 R >> >>")
    for k in range(FANOUT_DEPTH):
        n = 6 + k
        if k + 1 < FANOUT_DEPTH:
            data = b" ".join([b"/F Do"] * FANOUT_WIDTH)
            res = "/Resources << /XObject << /F %d 0 R >> >>" % (n + 1)
        else:
            data = b"0 0 1 1 re f"
            res = ""
        p.add(n, stream_obj(n, "/Type /XObject /Subtype /Form /BBox [0 0 1 1] %s" % res, data))
    x, _ = p.xref_table(6 + FANOUT_DEPTH)
    return p.finish(x)


def objstm_self_container():
    # Xref stream says object 5 is object 0 of object stream 5 (itself).
    # Object 5 is referenced by the page (/Rotate 5 0 R) so a resolver must follow it.
    p = Pdf()
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R >>"))
    p.add(2, plain_obj(2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"))
    p.add(3, plain_obj(3, "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Rotate 5 0 R "
                          "/Resources << >> >>"))
    types = {i: (1, p.offs[i], 0) for i in (1, 2, 3)}
    types[5] = (2, 5, 0)
    x = p.xref_stream(4, 6, types)
    return p.finish(x)


def deep_nesting():
    p = Pdf()
    deep = b"[" * DEEP + b"]" * DEEP
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R /Deep 6 0 R >>"))
    p.add(2, plain_obj(2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"))
    p.add(3, plain_obj(3, "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Resources << >> >>"))
    p.add(6, plain_obj(6, deep))
    x, _ = p.xref_table(7)
    return p.finish(x)


def objstm(n, members, count=None):
    """Uncompressed object stream `n` holding `members` [(num, direct object)]; `count`
    overrides /N (default: the number of members)."""
    pairs, body = [], b""
    for num, obj in members:
        pairs.append(b"%d %d" % (num, len(body)))
        body += obj.encode() + b"\n"
    hdr = b" ".join(pairs) + b"\n"
    cnt = len(members) if count is None else count
    return stream_obj(n, "/Type /ObjStm /N %d /First %d" % (cnt, len(hdr)), hdr + body)


PAGES2 = "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"
PAGE3 = "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Resources << >> >>"


def repair_only(*objs):
    """A catalog (object 1, classic) and `objs` [(num, raw)], with NO cross-reference data
    and no trailer: only the repair path (task 12.7e, rule R6) can open it."""
    p = Pdf()
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R >>"))
    for n, raw in objs:
        p.add(n, raw)
    p.buf += b"%%EOF\n"
    return bytes(p.buf)


def objstm_n_overflow():
    # /N claims 1000 members but the header holds 2 pairs: the strict header check rejects
    # the container, R6 adds nothing (objects 2 and 3 stay undefined).
    return repair_only((4, objstm(4, [(2, PAGES2), (3, PAGE3)], count=1000)))


def objstm_dup_claim():
    # Containers 4 and 6 both list object 3 (different page sizes); the newest (6) wins.
    page_b = "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 100 100] /Resources << >> >>"
    return repair_only((4, objstm(4, [(2, PAGES2), (3, PAGE3)])),
                       (6, objstm(6, [(3, page_b)])))


def objstm_nested():
    # Container 4 lists object 6, which is itself a (classic) container, and object 5, an
    # object-stream dictionary that exists only inside 4 (a compressed "container"), and
    # holds the full text of a third container (object 7) inside a string member. R6 keeps 6
    # in use with its own members (3), gives 5 a compressed entry, never reads 5 or 7 as
    # containers, and 7 is no scan hit (the scan jumps over container 4).
    inner7 = objstm(7, [(2, "<< /Type /Pages /Kids [] /Count 0 >>")]).decode("latin-1")
    return repair_only(
        (4, objstm(4, [(6, "<< >>"), (5, "<< /Type /ObjStm /N 1 /First 4 >>"), (2, PAGES2),
                       (8, "(" + inner7.replace("(", "").replace(")", "") + ")")])),
        (6, objstm(6, [(3, PAGE3)])))


def objstm_huge_n():
    # /N at limits.maxObjects (8388607) with a 2-pair header: the header parse stops at the
    # end of the header data; /N above it: limitExceeded before any decode. Neither adds.
    return repair_only((4, objstm(4, [(2, PAGES2), (3, PAGE3)], count=8388607)),
                       (6, objstm(6, [(9, "1")], count=99999999)))


# ---------------------------------------------------------------------------------------------
# Long-structure files (task 13.5; Plan.md section 6 Phase 13, M13 part 1). Each one is a long
# but otherwise well-formed structure: a 1M-segment path, 100k-key dictionaries, 2,000 stacked
# clips, many full-page fills, and one file per super-linear probe of the scaling suite
# (Tests/Scaling.lean). Tests/Adversarial.lean (`longFiles`) records the outcome and a time
# budget per stage for each.
#
# Compression goes through `zdeflate`, a small DEFLATE encoder (RFC 1951 dynamic-Huffman block,
# greedy LZ77) written here, so the bytes do not depend on the zlib Python links against (the
# bombs corpus does depend on it). The stdlib zlib is used only to check the encoder's output
# (`zlib.decompress` round trip) and for the Adler-32 checksum.
# ---------------------------------------------------------------------------------------------

_LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99,
             115, 131, 163, 195, 227, 258]
_LEN_EXTRA = [0] * 8 + [1] * 4 + [2] * 4 + [3] * 4 + [4] * 4 + [5] * 4 + [0]
_DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025,
              1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
_DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11,
               12, 12, 13, 13]
_CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def _len_code(ln):
    """(symbol 257..285, extra value, extra bits) of match length `ln` (3..258)."""
    if ln == 258:
        return 285, 0, 0
    c = 0
    while c + 1 < 28 and _LEN_BASE[c + 1] <= ln:
        c += 1
    return 257 + c, ln - _LEN_BASE[c], _LEN_EXTRA[c]


def _dist_code(d):
    """(code 0..29, extra value, extra bits) of distance `d` (1..32768)."""
    c = 0
    while c + 1 < 30 and _DIST_BASE[c + 1] <= d:
        c += 1
    return c, d - _DIST_BASE[c], _DIST_EXTRA[c]


_LENS = [None] * 3 + [_len_code(ln) for ln in range(3, 259)]


def _huff_lengths(freq, limit):
    """Code lengths of a Huffman code for `freq` with no length above `limit` (frequencies are
    halved until the code fits); deterministic: ties broken by creation order. At least two
    symbols must have a nonzero frequency."""
    f = list(freq)
    while True:
        heap = [(x, i, (i,)) for i, x in enumerate(f) if x > 0]
        heapq.heapify(heap)
        lens = [0] * len(f)
        uid = len(f)
        while len(heap) > 1:
            a = heapq.heappop(heap)
            b = heapq.heappop(heap)
            for s in a[2] + b[2]:
                lens[s] += 1
            heapq.heappush(heap, (a[0] + b[0], uid, a[2] + b[2]))
            uid += 1
        if max(lens) <= limit:
            return lens
        f = [max(1, x // 2) if x > 0 else 0 for x in f]


def _canon(lens):
    """Canonical Huffman codes (RFC 1951 section 3.2.2) for `lens`, bit-reversed for an
    LSB-first writer: [(code, bits)]."""
    mx = max(lens)
    bl_count = [0] * (mx + 1)
    for ln in lens:
        if ln:
            bl_count[ln] += 1
    code, nxt = 0, [0] * (mx + 2)
    for b in range(1, mx + 1):
        code = (code + bl_count[b - 1]) << 1
        nxt[b] = code
    out = []
    for ln in lens:
        if ln:
            out.append((_rev(nxt[ln], ln), ln))
            nxt[ln] += 1
        else:
            out.append((0, 0))
    return out


def _rev(v, k):
    """The `k` low bits of `v` in reverse order (Huffman codes are sent MSB first)."""
    r = 0
    for _ in range(k):
        r = (r << 1) | (v & 1)
        v >>= 1
    return r


class _Bits:
    """LSB-first bit writer."""
    def __init__(self):
        self.out = bytearray()
        self.acc = 0
        self.n = 0

    def put(self, v, k):
        self.acc |= v << self.n
        self.n += k
        if self.n >= 64:
            while self.n >= 8:
                self.out.append(self.acc & 255)
                self.acc >>= 8
                self.n -= 8

    def done(self):
        while self.n > 0:
            self.out.append(self.acc & 255)
            self.acc >>= 8
            self.n -= 8
        return bytes(self.out)


def _mlen(data, i, j, m):
    """Length of the common prefix (at most `m`) of data[i:] and data[j:]."""
    if data[i:i + m] == data[j:j + m]:
        return m
    lo, hi = 0, m
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if data[i:i + mid] == data[j:j + mid]:
            lo = mid
        else:
            hi = mid
    return lo


def _lz77(data, hints):
    """Greedy LZ77 tokens of `data`: a byte (literal) or (length, distance), over the last
    occurrence of each 4-byte string and the distances in `hints`."""
    toks = []
    n = len(data)
    last = {}
    i = 0
    while i < n:
        bl, bd = 0, 0
        if i + 4 <= n:
            k4 = data[i:i + 4]
            m = min(258, n - i)
            j = last.get(k4)
            cands = list(hints)
            if j is not None:
                cands.append(i - j)
            for d in cands:
                if 0 < d <= i and d <= 32768 and data[i - d:i - d + 4] == k4:
                    ln = _mlen(data, i, i - d, m)
                    if ln > bl:
                        bl, bd = ln, d
            last[k4] = i
        if bl >= 4:
            toks.append((bl, bd))
            if bl < 32:
                for q in range(i + 1, min(i + bl, n - 3)):
                    last[data[q:q + 4]] = q
            i += bl
        else:
            toks.append(data[i])
            i += 1
    return toks


def _cl_runs(lens):
    """Run-length coding of a code-length sequence: [(symbol 0..18, extra value, extra bits)]."""
    out = []
    i = 0
    while i < len(lens):
        v = lens[i]
        r = 1
        while i + r < len(lens) and lens[i + r] == v:
            r += 1
        i += r
        if v == 0:
            while r >= 11:
                k = min(r, 138)
                out.append((18, k - 11, 7))
                r -= k
            if r >= 3:
                out.append((17, r - 3, 3))
                r = 0
            out.extend([(0, 0, 0)] * r)
        else:
            out.append((v, 0, 0))
            r -= 1
            while r >= 3:
                k = min(r, 6)
                out.append((16, k - 3, 2))
                r -= k
            out.extend([(v, 0, 0)] * r)
    return out


_zcache = {}


def zdeflate(data, hints=(), toks=None):
    """zlib stream (RFC 1950) of `data`: one dynamic-Huffman DEFLATE block (RFC 1951) over
    greedy LZ77 tokens (`_lz77`; `hints` are extra match distances, e.g. the period of a
    repeated pattern), or over the given tokens `toks` (which must spell `data`).
    Deterministic and independent of the zlib library; checked by a round trip through
    `zlib.decompress`."""
    key = (hashlib.sha256(data).digest(), tuple(hints))
    if key in _zcache:
        return _zcache[key]
    if toks is None:
        toks = _lz77(data, hints)
    lf, df = [0] * 286, [0] * 30
    lf[256] = 1
    lf[0] = max(lf[0], 1)          # at least two literal/length codes
    df[0] = df[1] = 1              # at least two distance codes (a complete code)
    for t in toks:
        if isinstance(t, int):
            lf[t] += 1
        else:
            lf[_LENS[t[0]][0]] += 1
            df[_dist_code(t[1])[0]] += 1
    ll, dl = _huff_lengths(lf, 15), _huff_lengths(df, 15)
    nlit = max(257, max(i for i, x in enumerate(ll) if x) + 1)
    ndist = max(1, max(i for i, x in enumerate(dl) if x) + 1)
    runs = _cl_runs(ll[:nlit] + dl[:ndist])
    cf = [0] * 19
    for s, _, _ in runs:
        cf[s] += 1
    if sum(1 for x in cf if x) < 2:
        cf[0 if cf[0] == 0 else 1] += 1
    cl = _huff_lengths(cf, 7)
    ncl = max(4, max(k + 1 for k, s in enumerate(_CL_ORDER) if cl[s]))
    lc, dc, cc = _canon(ll), _canon(dl), _canon(cl)
    bw = _Bits()
    bw.put(1, 1)   # BFINAL
    bw.put(2, 2)   # BTYPE 10: dynamic Huffman
    bw.put(nlit - 257, 5)
    bw.put(ndist - 1, 5)
    bw.put(ncl - 4, 4)
    for k in range(ncl):
        bw.put(cl[_CL_ORDER[k]], 3)
    for s, v, b in runs:
        bw.put(*cc[s])
        if b:
            bw.put(v, b)
    dcache = {}
    for t in toks:
        if isinstance(t, int):
            bw.put(*lc[t])
        else:
            s, v, b = _LENS[t[0]]
            bw.put(*lc[s])
            if b:
                bw.put(v, b)
            if t[1] not in dcache:
                dcache[t[1]] = _dist_code(t[1])
            c, v, b = dcache[t[1]]
            bw.put(*dc[c])
            if b:
                bw.put(v, b)
    bw.put(*lc[256])
    out = b"\x78\x01" + bw.done() + struct.pack(">I", zlib.adler32(data))
    assert zlib.decompress(out) == data, "zdeflate round trip failed"
    _zcache[key] = out
    return out


def zstream(n, dict_inner, data, hints=()):
    """Stream object `n` with /Filter /FlateDecode over `data`."""
    return stream_obj(n, (dict_inner + " /Filter /FlateDecode").strip(), zdeflate(data, hints))


def objstm_z(n, members):
    """Flate object stream `n` holding `members` [(num, direct object text)]."""
    pairs, parts, size = [], [], 0
    for num, obj in members:
        pairs.append(b"%d %d" % (num, size))
        b = (obj if isinstance(obj, bytes) else obj.encode()) + b"\n"
        parts.append(b)
        size += len(b)
    hdr = b" ".join(pairs) + b"\n"
    return zstream(n, "/Type /ObjStm /N %d /First %d" % (len(members), len(hdr)),
                   hdr + b"".join(parts))


OBJSTM_CHUNK = 1000


def xs_doc(plain, packed, chunk=OBJSTM_CHUNK):
    """A PDF 1.5-style file: `plain` [(num, raw object bytes)] as classic objects, `packed`
    [(num, body text)] in Flate object streams of at most `chunk` members each (numbered after
    every other object), then a Flate cross-reference stream (the last object). Root is 1."""
    p = Pdf()
    types = {}
    for num, raw in plain:
        p.add(num, raw)
        types[num] = (1, p.offs[num], 0)
    nxt = max([num for num, _ in plain] + [num for num, _ in packed]) + 1
    for c in range(0, len(packed), chunk):
        part = packed[c:c + chunk]
        cn = nxt
        nxt += 1
        p.add(cn, objstm_z(cn, part))
        types[cn] = (1, p.offs[cn], 0)
        for k, (num, _) in enumerate(part):
            types[num] = (2, cn, k)
    x = p.xref_stream(nxt, nxt + 1, types, flate=True)
    return p.finish(x)


LETTER = "[0 0 612 792]"
HELV = "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>"
HELLO = b"BT /F1 24 Tf 72 700 Td (Hello) Tj ET\n"


def page_doc(content, resources="<< /Font << /F1 5 0 R >> >>", catalog_extra="", page_extra="",
             extra=(), box=LETTER, hints=(), chunk=OBJSTM_CHUNK):
    """One Letter page: catalog 1, pages 2, page 3 and font 5 packed in an object stream,
    the content 4 a Flate stream, then `extra` [(num, body text)] packed too (object streams
    of at most `chunk` members)."""
    packed = [(1, "<< /Type /Catalog /Pages 2 0 R %s>>" % catalog_extra),
              (2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"),
              (3, "<< /Type /Page /Parent 2 0 R /MediaBox %s /Contents 4 0 R /Resources %s %s>>"
               % (box, resources, page_extra)),
              (5, HELV)] + list(extra)
    return xs_doc([(4, zstream(4, "", content, hints))], packed, chunk=chunk)


def keys(n):
    """`n` distinct name keys `/K0` .. with the value 0 (text)."""
    return "".join("/K%d 0 " % i for i in range(n))


LONG_PATH_SEGMENTS = 1_000_000
LONG_PATH_PERIOD = 1000


def long_path():
    # One path of 1,000,000 `l` segments (a 1,000-point zig-zag over the page, repeated)
    # closed by one fill: the path builder (13.1) and the fill's edge table.
    period = b"".join(b"%d %d l\n" % (6 + (j * 37) % 600, 6 + (j * 53) % 780)
                      for j in range(LONG_PATH_PERIOD))
    content = (b"0 0 1 rg\n6 6 m\n" + period * (LONG_PATH_SEGMENTS // LONG_PATH_PERIOD) + b"f\n")
    return page_doc(content, resources="<< >>", hints=(len(period),))


LONG_STROKE_SEGMENTS = 1_000_000


def long_stroke(n=LONG_STROKE_SEGMENTS):
    # The zig-zag of `long_path` (n `l` segments, a whole number of 1,000-point periods)
    # stroked once with the default 1-unit line (13.46): the fill of the stroke outline is
    # charged to the render work allowance, so the render ends in `limitExceeded .renderWork`
    # without rasterizing the outline.
    period = b"".join(b"%d %d l\n" % (6 + (j * 37) % 600, 6 + (j * 53) % 780)
                      for j in range(LONG_PATH_PERIOD))
    content = (b"0 0 1 RG\n6 6 m\n" + period * (n // LONG_PATH_PERIOD) + b"S\n")
    return page_doc(content, resources="<< >>", hints=(len(period),))


def zigzag(n=LONG_STROKE_SEGMENTS):
    """The zig-zag of `long_path` as one stroked subpath of n `l` segments, and its period."""
    period = b"".join(b"%d %d l\n" % (6 + (j * 37) % 600, 6 + (j * 53) % 780)
                      for j in range(LONG_PATH_PERIOD))
    return b"6 6 m\n" + period * (n // LONG_PATH_PERIOD) + b"S\n", period


SHADING_PATTERN = ("<< /PatternType 2 /Shading << /ShadingType 2 /ColorSpace /DeviceRGB "
                   "/Coords [0 0 612 0] /Function << /FunctionType 2 /Domain [0 1] /C0 [1 0 0] "
                   "/C1 [0 0 1] /N 1 >> >> >>")


def pattern_stroke(tiling):
    # The long-stroke zig-zag stroked with a pattern colour `/Pattern CS /P0 SCN` (13.56: the
    # pattern stroker streams the outline as the solid one): a shading pattern (axial, packed
    # in the object stream) or a coloured tiling pattern (a plain stream object 6).
    path, period = zigzag()
    content = b"/Pattern CS /P0 SCN\n" + path
    packed = [(1, "<< /Type /Catalog /Pages 2 0 R >>"),
              (2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"),
              (3, "<< /Type /Page /Parent 2 0 R /MediaBox %s /Contents 4 0 R "
                  "/Resources << /Pattern << /P0 6 0 R >> >> >>" % LETTER)]
    plain = [(4, zstream(4, "", content, (len(period),)))]
    if tiling:
        plain.append((6, stream_obj(6, "/PatternType 1 /PaintType 1 /TilingType 1 "
                                       "/BBox [0 0 10 10] /XStep 10 /YStep 10 /Resources << >>",
                                    b"1 0 0 rg 0 0 5 5 re f\n")))
    else:
        packed.append((6, SHADING_PATTERN))
    return xs_doc(plain, packed)


def long_stroke_shading():
    return pattern_stroke(False)


def long_stroke_tiling():
    return pattern_stroke(True)


def dashed_stroke(dash):
    # The long-stroke zig-zag stroked with the dash pattern `dash` (13.58: dashed strokes are
    # streamed; `Limits.maxDashSteps` = 100,000 bounds the dash walk, above it the path is
    # stroked solid).
    path, period = zigzag()
    return page_doc(b"0 0 1 RG\n" + dash + b" 0 d\n" + path, resources="<< >>",
                    hints=(len(period),))


def long_stroke_dashed():
    # `[2000 1000] 0 d`: the subpath is about 1.38e8 units long, so its dash estimate
    # (2 * (floor(len / 3000) + 2) + 2 = 92,224) is within the 100,000 dash steps and the walk
    # runs (about 46,000 dashes of ~14 segments each).
    return dashed_stroke(b"[2000 1000]")


def long_stroke_dashed_solid():
    # `[3 2] 0 d`: the estimate is far above the dash budget, so the path is stroked solid
    # after the estimate pass.
    return dashed_stroke(b"[3 2]")

LONG_TEXT_GLYPHS = 32_000


def long_stroked_text(n=LONG_TEXT_GLYPHS):
    # One `1 Tr` text run of n glyphs `A` of Tests/fonts/tiny.ttf (embedded /FontFile2), 700 pt
    # with Tc -420 (zero advance: every glyph on one spot), stroked (13.51): the fill of the
    # stroke outline is charged to the render work allowance, and the outline is built against
    # what is left of it (13.54), so the render ends in `limitExceeded .renderWork` without
    # building or rasterizing the whole outline.
    with open(os.path.join(HERE, "..", "fonts", "tiny.ttf"), "rb") as f:
        ttf = f.read()
    content = b"BT /F1 700 Tf -420 Tc 1 Tr 2 w 0 0 1 RG 100 100 Td (" + b"A" * n + b") Tj ET\n"
    packed = [(1, "<< /Type /Catalog /Pages 2 0 R >>"),
              (2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"),
              (3, "<< /Type /Page /Parent 2 0 R /MediaBox %s /Contents 4 0 R "
                  "/Resources << /Font << /F1 5 0 R >> >> >>" % LETTER),
              (5, "<< /Type /Font /Subtype /TrueType /BaseFont /SafePdfTiny /FirstChar 65"
                  " /LastChar 65 /Widths [600] /Encoding /WinAnsiEncoding /FontDescriptor 6 0 R >>"),
              (6, "<< /Type /FontDescriptor /FontName /SafePdfTiny /Flags 32 /FontFile2 7 0 R >>")]
    return xs_doc([(4, zstream(4, "", content, (1,))),
                   (7, zstream(7, "/Length1 %d" % len(ttf), ttf))], packed)


WIDE_KEYS = 100_000


def wide_dict():
    # The catalog (packed in an object stream) has 100,000 distinct keys (13.2).
    return page_doc(HELLO, catalog_extra=keys(WIDE_KEYS))


def wide_inline_dict():
    # An inline image whose dictionary has 100,000 distinct keys (13.2, the inline path).
    content = (HELLO + b"q 100 0 0 100 72 500 cm BI /W 1 /H 1 /BPC 8 /CS /G "
               + keys(WIDE_KEYS).encode() + b"ID \x80 EI Q\n")
    return page_doc(content)


CLIP_STACK = 2000


def clip_stack():
    # 2,000 nested clips (quadrilaterals, each a little different) under one `q`, then one
    # full-page fill: the clip-mask work (13.4c) runs into the render work allowance (13.4b).
    clips = b"".join(b"%d %d m %d %d l %d %d l %d %d l h W n\n"
                     % (i % 50, i % 37, 612 - i % 43, i % 29, 612 - i % 31, 792 - i % 47,
                        i % 41, 792 - i % 53) for i in range(CLIP_STACK))
    return page_doc(b"q\n" + clips + b"0 0 1 rg 0 0 612 792 re f\nQ\n", resources="<< >>")


FULL_FILLS = 10_000


def full_fills():
    # 10,000 full-page fills in changing colours: each one costs a page of pixel work, so the
    # render work allowance (13.4b) stops the render.
    fills = b"".join(b"%d %d %d rg 0 0 612 792 re f\n" % (i % 2, i // 2 % 2, i // 4 % 2)
                     for i in range(FULL_FILLS))
    return page_doc(fills, resources="<< >>", hints=(len(fills) // FULL_FILLS * 8,))


PAGE_KIDS = 30_000


def page_tree_kids():
    # A root /Pages node with 30,000 kids, all pages packed in object streams of 1,000 members
    # (13.22; 13.5 used streams of 100, the size qpdf uses, while every page fetch on the text
    # and render paths decoded its whole container: fixed by 13.37, restored by 13.38).
    kids = " ".join("%d 0 R" % (3 + i) for i in range(PAGE_KIDS))
    packed = [(1, "<< /Type /Catalog /Pages 2 0 R >>"),
              (2, "<< /Type /Pages /MediaBox [0 0 10 10] /Count %d /Kids [%s] >>" % (PAGE_KIDS, kids))]
    packed += [(3 + i, "<< /Type /Page /Parent 2 0 R >>") for i in range(PAGE_KIDS)]
    return xs_doc([], packed)


OBJSTM_PAGES = 7500


def objstm_pages():
    # 7,500 pages, the catalog and the page tree all in one object stream (13.37: every page
    # fetch on the text and render paths decoded the whole container, 34 s for a pass).
    kids = " ".join("%d 0 R" % (3 + i) for i in range(OBJSTM_PAGES))
    packed = [(1, "<< /Type /Catalog /Pages 2 0 R >>"),
              (2, "<< /Type /Pages /MediaBox [0 0 10 10] /Count %d /Kids [%s] >>"
               % (OBJSTM_PAGES, kids))]
    packed += [(3 + i, "<< /Type /Page /Parent 2 0 R >>") for i in range(OBJSTM_PAGES)]
    return xs_doc([], packed, chunk=len(packed))


REVISIONS = 4000


def many_revisions():
    # 4,000 incremental updates (the default limit Limits.maxRevisions is 4,096): revision i
    # rewrites object 6 (referenced from the catalog) and adds object 7 + i (13.23, 13.30: the
    # merged list grows by one object per revision). Only the last revision has `startxref`
    # (the chain is walked from there through /Prev), which keeps the file small.
    p = Pdf()
    basic_objs(p, content=HELLO, extra_catalog="/Rev 6 0 R ")
    p.add(6, plain_obj(6, "0"))
    prev, _ = p.xref_table(7)
    for i in range(REVISIONS):
        o6 = len(p.buf)
        p.buf += plain_obj(6, "%d" % (i + 1))
        num = 7 + i
        on = len(p.buf)
        p.buf += plain_obj(num, "%d" % i)
        x = len(p.buf)
        p.buf += (b"xref\n6 2\n%010d 00000 n \n%010d 00000 n \n" % (o6, on)
                  if num == 7 else
                  b"xref\n6 1\n%010d 00000 n \n%d 1\n%010d 00000 n \n" % (o6, num, on))
        p.buf += b"trailer\n<< /Size %d /Root 1 0 R /Prev %d >>\n" % (num + 1, prev)
        prev = x
    return p.finish(prev)


LOOKUPS = 30_000
XOBJECT_LOOKUPS = LOOKUPS   # below the form-expansion cap Limits.maxFormsPerPage = 100,000


def grid(i):
    """A position on the Letter page for item `i`."""
    return 20 + (i * 7) % 570, 20 + (i * 13 // 7) % 750


def lookups_font(n=None, indirect=False):
    # 30,000 `Tf` lookups into a 30,000-entry /Font dictionary, all naming the same font
    # (13.24, 13.31); `indirect`: the /Font dictionary is an object of its own
    # (/Resources << /Font 6 0 R >>).
    n = LOOKUPS if n is None else n
    body = "".join("/R%d 10 Tf (a) Tj " % i for i in range(n)).encode()
    fonts = "<< %s>>" % "".join("/R%d 5 0 R " % i for i in range(n))
    if indirect:
        return page_doc(b"BT 0 400 Td " + body + b"ET\n", resources="<< /Font 6 0 R >>",
                        extra=[(6, fonts)])
    return page_doc(b"BT 0 400 Td " + body + b"ET\n", resources="<< /Font %s >>" % fonts)


FONT_INDIRECT_LOOKUPS = LOOKUPS


def lookups_font_indirect():
    # As lookups-font.pdf with an indirect /Font dictionary (13.31's indirect categories). 13.5
    # cut it to 1,000 lookups while it was quadratic (30,000 ran over 6 minutes); linear since
    # 13.33's per-frame category cache, restored to 30,000 by 13.38.
    return lookups_font(FONT_INDIRECT_LOOKUPS, indirect=True)


def lookups_xobject():
    # 30,000 `Do` lookups into a 30,000-entry /XObject dictionary, all the same tiny form.
    body = "".join("/R%d Do " % i for i in range(XOBJECT_LOOKUPS)).encode()
    res = "<< /XObject << %s>> >>" % "".join("/R%d 6 0 R " % i for i in range(XOBJECT_LOOKUPS))
    packed = [(1, "<< /Type /Catalog /Pages 2 0 R >>"),
              (2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"),
              (3, "<< /Type /Page /Parent 2 0 R /MediaBox %s /Contents 4 0 R /Resources %s >>"
               % (LETTER, res))]
    form = stream_obj(6, "/Type /XObject /Subtype /Form /BBox [0 0 1 1]", b"0 0 1 1 re f")
    return xs_doc([(4, zstream(4, "", body)), (6, form)], packed)


def lookups_extgstate():
    # 30,000 `gs` lookups into a 30,000-entry /ExtGState dictionary, each followed by a
    # small fill (all at one place, which keeps the file small).
    body = "".join("/R%d gs 50 50 5 5 re f\n" % i for i in range(LOOKUPS)).encode()
    res = "<< /ExtGState << %s>> >>" % "".join("/R%d << /ca 0.5 >> " % i
                                                for i in range(LOOKUPS))
    return page_doc(body, resources=res)


def lookups_colorspace():
    # 30,000 `cs` lookups into a 30,000-entry /ColorSpace dictionary (CalGray), each followed
    # by a small fill (all at one place).
    body = "".join("/R%d cs 0.5 sc 50 50 5 5 re f\n" % i for i in range(LOOKUPS)).encode()
    res = "<< /ColorSpace << %s>> >>" % "".join(
        "/R%d [/CalGray << /WhitePoint [0.95 1 1.09] >>] " % i for i in range(LOOKUPS))
    return page_doc(body, resources=res)


DISTINCT_FONTS = 30_000


def distinct_fonts():
    # 30,000 distinct font objects (all Helvetica), each selected once (13.31: the font table;
    # 10,000 in 13.5, restored by 13.38).
    body = "".join("/R%d 10 Tf (a) Tj " % i for i in range(DISTINCT_FONTS)).encode()
    res = "<< /Font << %s>> >>" % "".join("/R%d %d 0 R " % (i, 6 + i) for i in range(DISTINCT_FONTS))
    return page_doc(b"BT 0 400 Td " + body + b"ET\n", resources=res,
                    extra=[(6 + i, HELV) for i in range(DISTINCT_FONTS)])


DEST_NAMES = 30_000
DEST_LINKS = 4096     # the annotations a page is read for (Core.Annot.maxAnnots); 1,000 in 13.5
TREE_NAMES = 30_000   # 10,000 in 13.5
TREE_LINKS = 4096     # 1,000 in 13.5
OBJSTM_LINKS = 5000   # above the 4,096 annotations a page is read for (Core.Annot.maxAnnots)


def links(n, dest):
    """`n` link annotations (objects 6 ..) with destination `dest(i)`, and the /Annots entry."""
    objs = [(6 + i, "<< /Type /Annot /Subtype /Link /Rect [72 72 82 82] /Border [0 0 0] /Dest %s >>"
             % dest(i)) for i in range(n)]
    annots = "/Annots [%s]" % " ".join("%d 0 R" % (6 + i) for i in range(n))
    return objs, annots


def dests_names():
    # 4,096 links to named destinations in a 30,000-entry catalog /Dests dictionary (13.24).
    objs, annots = links(DEST_LINKS, lambda i: "/N%d" % (i * (DEST_NAMES // DEST_LINKS)))
    dests = "/Dests << %s>>" % "".join("/N%d [3 0 R /Fit] " % i
                                       for i in range(DEST_NAMES))
    return page_doc(HELLO, catalog_extra=dests, page_extra=annots, extra=objs)


def dests_name_tree():
    # 4,096 links to string-named destinations in a flat 30,000-entry /Names /Dests name
    # tree (13.31: one tree walk per lookup before).
    n0 = 6 + TREE_LINKS
    objs, annots = links(TREE_LINKS, lambda i: "(N%06d)" % (i * (TREE_NAMES // TREE_LINKS)))
    tree = "<< /Names [%s] >>" % " ".join("(N%06d) [3 0 R /Fit]" % i
                                          for i in range(TREE_NAMES))
    return page_doc(HELLO, catalog_extra="/Names << /Dests %d 0 R >>" % n0, page_extra=annots,
                    extra=objs + [(n0, tree)])


def objstm_annots():
    # 5,000 link annotations, with the catalog, page tree, page and font, all in one object
    # stream, fetched one by one (13.25; 13.37: one container decode per fetch on the text
    # and render paths made this quadratic).
    objs, annots = links(OBJSTM_LINKS, lambda i: "[3 0 R /Fit]")
    return page_doc(HELLO, page_extra=annots, extra=objs, chunk=OBJSTM_LINKS + 4)


CACHE_CONTAINERS = 64
CACHE_SMALL = 1_000_000
CACHE_LARGE = 3 << 20


def objstm_padded(n, members, size):
    """Flate object stream `n` holding `members` [(num, direct object text)], padded with
    spaces to `size` decoded bytes."""
    pairs, parts, off = [], [], 0
    for num, obj in members:
        pairs.append(b"%d %d" % (num, off))
        parts.append(obj.encode() + b"\n")
        off += len(parts[-1])
    hdr = b" ".join(pairs) + b"\n"
    data = hdr + b"".join(parts)
    data += b" " * (size - len(data))
    return zstream(n, "/Type /ObjStm /N %d /First %d" % (len(members), len(hdr)), data, (1,))


def objstm_cache():
    # 64 pages, each with its font dictionary in its own object stream (13.43: the
    # document-lifetime container cache `Doc.objs`, which text and render fetch the fonts
    # through, held every decoded container). The pages are plain objects, so opening decodes
    # no container. With the default 64 MiB cap (`Limits.maxCachedObjStmBytes`) each
    # container's share is 1 MiB: the 32 odd ones (1,000,000 decoded bytes) are kept, the 32
    # even ones (3 MiB) are over their share and kept only in a call's window (13.53). 132 MB decoded
    # in all from 145 KB. Every page draws "Hi" (a shared content stream, plain object 3).
    n = CACHE_CONTAINERS
    p = Pdf()
    types = {}
    kids = " ".join("%d 0 R" % (4 + i) for i in range(n))
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R >>"))
    p.add(2, plain_obj(2, "<< /Type /Pages /MediaBox [0 0 20 20] /Count %d /Kids [%s] >>"
                       % (n, kids)))
    p.add(3, stream_obj(3, "", b"BT /F1 8 Tf 2 6 Td (Hi) Tj ET"))
    for i in range(n):
        p.add(4 + i, plain_obj(4 + i, "<< /Type /Page /Parent 2 0 R /Contents 3 0 R "
                               "/Resources << /Font << /F1 %d 0 R >> >> >>" % (4 + n + i)))
    for k in range(1, 4 + n):
        types[k] = (1, p.offs[k], 0)
    for i in range(n):
        font, cn = 4 + n + i, 4 + 2 * n + i
        size = CACHE_LARGE if i % 2 == 0 else CACHE_SMALL
        p.add(cn, objstm_padded(cn, [(font, HELV)], size))
        types[cn] = (1, p.offs[cn], 0)
        types[font] = (2, cn, 0)
    x = p.xref_stream(4 + 3 * n, 5 + 3 * n, types, flate=True)
    return p.finish(x)


REDECODE_CONTAINERS = 2
REDECODE_SIZE = 40 << 20
REDECODE_LINKS = 4097   # the 4,096 a page is read for (Core.Annot.maxAnnots) and one more, so
                        # that the writer fuzzer counts a save past the cap as finding F5


def objstm_redecode():
    # 4,097 link annotations split over two object streams of 40 MiB decoded each (13.53):
    # with the default 64 MiB cap (`Limits.maxCachedObjStmBytes`) each container's share of the
    # document's container cache is 32 MiB, so neither is kept, and the annotations alternate
    # between the two containers (annotation i in container i mod 2), so a one-container
    # window would not help either. Before 13.53 every annotation fetch decoded its whole
    # container again (4,096 x 40 MiB). Catalog, page tree, page, content and font are plain
    # objects, so opening decodes no container.
    n = REDECODE_LINKS
    p = Pdf()
    types = {}
    annots = " ".join("%d 0 R" % (6 + i) for i in range(n))
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R >>"))
    p.add(2, plain_obj(2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"))
    p.add(3, plain_obj(3, "<< /Type /Page /Parent 2 0 R /MediaBox %s /Contents 4 0 R "
                       "/Resources << /Font << /F1 5 0 R >> >> /Annots [%s] >>" % (LETTER, annots)))
    p.add(4, stream_obj(4, "", HELLO))
    p.add(5, plain_obj(5, HELV))
    for k in range(1, 6):
        types[k] = (1, p.offs[k], 0)
    c0 = 6 + n
    for c in range(REDECODE_CONTAINERS):
        cn = c0 + c
        members = [(6 + i, "<< /Type /Annot /Subtype /Link /Rect [72 72 82 82] /Border [0 0 0] "
                    "/Dest [3 0 R /Fit] >>") for i in range(c, n, REDECODE_CONTAINERS)]
        p.add(cn, objstm_padded(cn, members, REDECODE_SIZE))
        types[cn] = (1, p.offs[cn], 0)
        for k, (num, _) in enumerate(members):
            types[num] = (2, cn, k)
    nx = c0 + REDECODE_CONTAINERS
    x = p.xref_stream(nx, nx + 1, types, flate=True)
    return p.finish(x)


OVERSHARE_CONTAINERS = 8
OVERSHARE_SIZE = 130 << 20
OVERSHARE_FONTS = 64
OVERSHARE_LINKS = 4097  # past Core.Annot.maxAnnots, as objstm-redecode.pdf (writer fuzzer F5)


def run_tokens(prefix, size):
    """DEFLATE tokens of `prefix` followed by spaces up to `size` bytes: the prefix as
    literals, one space, then matches at distance 1 (no LZ77 search over the padding)."""
    toks = list(prefix)
    left = size - len(prefix)
    if left > 0:
        toks.append(32)
        left -= 1
    while left >= 258:
        toks.append((258, 1))
        left -= 258
    if left >= 3:
        toks.append((left, 1))
    else:
        toks.extend([32] * left)
    return toks


def objstm_double(n, members, size):
    """Object stream `n` holding `members` [(num, direct object text)], padded with spaces to
    `size` decoded bytes, encoded twice with /FlateDecode (`/Filter [/FlateDecode
    /FlateDecode]`): 130 MiB of padding is about 130 KB after one pass, under 1 KB after two."""
    pairs, parts, off = [], [], 0
    for num, obj in members:
        pairs.append(b"%d %d" % (num, off))
        parts.append(obj.encode() + b"\n")
        off += len(parts[-1])
    hdr = b" ".join(pairs) + b"\n"
    prefix = hdr + b"".join(parts)
    data = prefix + b" " * (size - len(prefix))
    inner = zdeflate(data, toks=run_tokens(prefix, size))
    return stream_obj(n, "/Type /ObjStm /N %d /First %d /Filter [/FlateDecode /FlateDecode]"
                      % (len(members), len(hdr)), zdeflate(inner))


def objstm_overshare():
    # Eight object streams of 130 MiB decoded each (13.57): together over the call's decode
    # budget (`Limits.maxDecodedTotalBytes`, 1 GiB), so each is over its 128 MiB share of a
    # call window (13.53) and was decoded again at every fetch. Container k holds font k and
    # link annotation k. The page uses 64 font names (font k mod 8) and lists 4,097 annotation
    # references (annotation i mod 8), so text, render, links and annotation listing fetch
    # from every container many times. Since 13.57 a viewer-path decode of a container is
    # capped at its share (`Doc.shareLimits`, 96 MiB here), so each container is decoded once
    # per document and its members fail with `limitExceeded`. Catalog, page tree, page and
    # content are plain objects, so opening decodes no container. 16 distinct members in all,
    # so that the writer's plain fetch of every object (`Write.Incremental.firstNew`) stays at
    # 16 decodes.
    n = OVERSHARE_CONTAINERS
    font0, annot0, c0 = 5, 5 + n, 5 + 2 * n
    p = Pdf()
    types = {}
    fonts = " ".join("/F%d %d 0 R" % (k, font0 + k % n) for k in range(OVERSHARE_FONTS))
    annots = " ".join("%d 0 R" % (annot0 + i % n) for i in range(OVERSHARE_LINKS))
    content = b"".join(b"BT /F%d 10 Tf %d %d Td (F%d) Tj ET\n"
                       % (k, 72 + 60 * (k % 8), 700 - 40 * (k // 8), k)
                       for k in range(OVERSHARE_FONTS))
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R >>"))
    p.add(2, plain_obj(2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"))
    p.add(3, plain_obj(3, "<< /Type /Page /Parent 2 0 R /MediaBox %s /Contents 4 0 R "
                       "/Resources << /Font << %s >> >> /Annots [%s] >>" % (LETTER, fonts, annots)))
    p.add(4, stream_obj(4, "", content))
    for k in range(1, 5):
        types[k] = (1, p.offs[k], 0)
    for c in range(n):
        cn = c0 + c
        members = [(font0 + c, HELV),
                   (annot0 + c, "<< /Type /Annot /Subtype /Link /Rect [%d 72 %d 82] "
                    "/Border [0 0 0] /Dest [3 0 R /Fit] >>" % (72 + 20 * c, 82 + 20 * c))]
        p.add(cn, objstm_double(cn, members, OVERSHARE_SIZE))
        types[cn] = (1, p.offs[cn], 0)
        for k, (num, _) in enumerate(members):
            types[num] = (2, cn, k)
    nx = c0 + n
    x = p.xref_stream(nx, nx + 1, types, flate=True)
    return p.finish(x)


LONG_NUMBER_DIGITS = 300          # a token of 302 bytes, over the 255-byte cap
LONG_NUMBER_HUGE_DIGITS = 4_000_000


def long_number(n, kind):
    # One number token `0.777...7` of n fraction digits (13.61: number tokens are at most
    # `maxNumberLen` = 255 bytes; before, the lexer built the mantissa digit by digit, quadratic
    # in n): `box`, the last /CropBox entry of the only page (the object parser); `content`, the
    # first operand of an `m` in the page's content stream (the content lexer). Classic objects
    # and xref table, so the bytes on disk are the bytes lexed.
    num = b"0." + b"7" * n
    content = (b"q 1 0 0 1 0 0 cm " + (num if kind == "content" else b"10")
               + b" 10 m 100 100 l S Q\n")
    p = Pdf()
    p.add(1, plain_obj(1, "<< /Type /Catalog /Pages 2 0 R >>"))
    p.add(2, plain_obj(2, "<< /Type /Pages /Kids [3 0 R] /Count 1 >>"))
    p.add(3, plain_obj(3, b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /CropBox [0 0 612 "
                          + (num if kind == "box" else b"792") + b"] /Contents 4 0 R >>"))
    p.add(4, stream_obj(4, "", content))
    x, _ = p.xref_table(5)
    return p.finish(x)


def long_number_box():
    return long_number(LONG_NUMBER_DIGITS, "box")


def long_number_content():
    return long_number(LONG_NUMBER_DIGITS, "content")


def long_number_huge():
    return long_number(LONG_NUMBER_HUGE_DIGITS, "content")


OUTLINE_ITEMS = 30_000


def flat_outline():
    # An outline of 30,000 sibling items (13.26), packed in object streams.
    n = OUTLINE_ITEMS
    items = [(6, "<< /Type /Outlines /First 7 0 R /Last %d 0 R /Count %d >>" % (n + 6, n))]
    for i in range(n):
        prev = "/Prev %d 0 R " % (i + 6) if i > 0 else ""
        nxt = "/Next %d 0 R " % (i + 8) if i + 1 < n else ""
        items.append((7 + i, "<< /Title (Item) /Parent 6 0 R %s%s/Dest [3 0 R /Fit] >>"
                      % (prev, nxt)))
    return page_doc(HELLO, catalog_extra="/Outlines 6 0 R", extra=items)


BRACKETS = 1_000_000


def unclosed_brackets():
    # Two pages: one content stream of 1,000,000 unclosed `[`, one of 1,000,000 unclosed `<<`,
    # each after a line of text (13.29).
    packed = [(1, "<< /Type /Catalog /Pages 2 0 R >>"),
              (2, "<< /Type /Pages /Kids [3 0 R 7 0 R] /Count 2 >>"),
              (3, "<< /Type /Page /Parent 2 0 R /MediaBox %s /Contents 4 0 R "
                  "/Resources << /Font << /F1 5 0 R >> >> >>" % LETTER),
              (5, HELV),
              (7, "<< /Type /Page /Parent 2 0 R /MediaBox %s /Contents 6 0 R "
                  "/Resources << /Font << /F1 5 0 R >> >> >>" % LETTER)]
    return xs_doc([(4, zstream(4, "", HELLO + b"[ " * BRACKETS, (2,))),
                   (6, zstream(6, "", HELLO + b"<< " * BRACKETS, (3,)))], packed)


# ---------------------------------------------------------------------------------------
# Signature attacks (task 14.13; Plan.md §6 Phase 14, M14 part 2)
#
# Really signed PDFs, signed here in pure Python so that the files are deterministic and
# `--check` needs no OpenSSL: fixed test keys (EC P-256 scalars and RSA-2048 primes derived
# from SHA-512 of a label), ECDSA with a nonce derived from the key and the message (as in
# RFC 6979, not its exact construction), RSA PKCS#1 v1.5, X.509 v3 certificates and CMS
# SignedData written with the small DER encoder below. Every signature is verified in Python
# right after it is made (`Key.verify`), and when `openssl` is installed `--check` also verifies
# the control files' CMS with `openssl cms -verify` (an independent check of the encoder).
#
# Each file is the one-page document of `sig_base`: a signature field `Sig1` (widget 4,
# signature dictionary 5), a text field `Amount` (widget 10, value `(100)`), page content 8
# ("Pay 100 EUR to Alice"), font 9; then the attack (see `Tests/adversarial/README.md`, section
# "Signature attacks", for every file and its expected verdict). The trust anchor is
# `sig-root.der` (EC P-256, self-signed). These keys are public test keys: never trust them.

SIG_LABEL = b"safe-pdf 14.13 adversarial signatures "
SIG_PH = 1400                       # bytes of the /Contents placeholder (2,800 hex digits)
SIG_TOKEN = b"<" + b"00" * SIG_PH + b">"
SIG_BR_W = 48                       # width of the /ByteRange text
SIG_BR_MARK = b"[" + b"#" * (SIG_BR_W - 2) + b"]"
VALID_PERIOD = (b"260101000000Z", b"360101000000Z")
EXPIRED_PERIOD = (b"200101000000Z", b"210101000000Z")
FUTURE_PERIOD = (b"270101000000Z", b"300101000000Z")
SIGNING_TIME = b"261205000000Z"


def tlv(tag, body):
    n = len(body)
    if n < 0x80:
        ln = bytes([n])
    else:
        lb = n.to_bytes((n.bit_length() + 7) // 8, "big")
        ln = bytes([0x80 | len(lb)]) + lb
    return bytes([tag]) + ln + body


def d_seq(*xs):
    return tlv(0x30, b"".join(xs))


def d_set(*xs):
    """DER SET OF: the elements sorted by their encodings."""
    return tlv(0x31, b"".join(sorted(xs)))


def d_int(v):
    return tlv(0x02, v.to_bytes(max(1, (v.bit_length() + 8) // 8), "big"))


def d_oid(s):
    arcs = [int(x) for x in s.split(".")]
    body = bytearray()
    for a in [40 * arcs[0] + arcs[1]] + arcs[2:]:
        enc = [a & 0x7F]
        a >>= 7
        while a:
            enc.append(0x80 | (a & 0x7F))
            a >>= 7
        body += bytes(reversed(enc))
    return tlv(0x06, bytes(body))


def d_oct(b):
    return tlv(0x04, b)


def d_bits(b, unused=0):
    return tlv(0x03, bytes([unused]) + b)


def d_ctx(n, body):
    return tlv(0xA0 | n, body)


D_NULL = b"\x05\x00"
D_TRUE = b"\x01\x01\xff"
OID_RSA = "1.2.840.113549.1.1.1"
OID_RSA_SHA256 = "1.2.840.113549.1.1.11"
OID_EC = "1.2.840.10045.2.1"
OID_P256 = "1.2.840.10045.3.1.7"
OID_ECDSA_SHA256 = "1.2.840.10045.4.3.2"
OID_SHA256 = "2.16.840.1.101.3.4.2.1"
OID_SHA384 = "2.16.840.1.101.3.4.2.2"
OID_DATA = "1.2.840.113549.1.7.1"
OID_SIGNED_DATA = "1.2.840.113549.1.7.2"
OID_CONTENT_TYPE = "1.2.840.113549.1.9.3"
OID_MESSAGE_DIGEST = "1.2.840.113549.1.9.4"
OID_SIGNING_TIME = "1.2.840.113549.1.9.5"
OID_ESS_V2 = "1.2.840.113549.1.9.16.2.47"
OID_CN = "2.5.4.3"
OID_O = "2.5.4.10"
OID_BC = "2.5.29.19"
OID_KU = "2.5.29.15"
OID_EKU = "2.5.29.37"
OID_SERVER_AUTH = "1.3.6.1.5.5.7.3.1"


def alg_id(oid, params=None):
    return d_seq(d_oid(oid), *(() if params is None else (params,)))


# P-256 (FIPS 186-4 D.1.2.3)
EC_P = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
EC_B = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
EC_N = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
EC_G = (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
        0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)


def ec_add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    if p[0] == q[0] and (p[1] + q[1]) % EC_P == 0:
        return None
    if p == q:
        lam = 3 * (p[0] * p[0] - 1) * pow(2 * p[1], -1, EC_P) % EC_P
    else:
        lam = (q[1] - p[1]) * pow(q[0] - p[0], -1, EC_P) % EC_P
    x = (lam * lam - p[0] - q[0]) % EC_P
    return (x, (lam * (p[0] - x) - p[1]) % EC_P)


def ec_mul(k, p):
    r = None
    while k:
        if k & 1:
            r = ec_add(r, p)
        p = ec_add(p, p)
        k >>= 1
    return r


def sha256(b):
    return hashlib.sha256(b).digest()


def det_int(label, bits):
    out = b""
    i = 0
    while len(out) * 8 < bits:
        out += hashlib.sha512(SIG_LABEL + label + b" %d" % i).digest()
        i += 1
    return int.from_bytes(out, "big") >> (len(out) * 8 - bits)


def is_prime(n):
    """Miller-Rabin with the first 20 primes as bases (deterministic; ample for test keys)."""
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def det_prime(label, bits):
    x = det_int(label, bits) | (3 << (bits - 2)) | 1
    while not (is_prime(x) and (x - 1) % 65537 != 0):
        x += 2
    return x


def ecdsa_der(r, s):
    return d_seq(d_int(r), d_int(s))


def ecdsa_parse(sig):
    """(r, s) of a DER ECDSA-Sig-Value written by `ecdsa_der`."""
    assert sig[0] == 0x30
    i = 2
    vals = []
    for _ in range(2):
        assert sig[i] == 0x02
        ln = sig[i + 1]
        vals.append(int.from_bytes(sig[i + 2:i + 2 + ln], "big"))
        i += 2 + ln
    return vals[0], vals[1]


class Key:
    """A test key: EC P-256 (`ec`) or RSA-2048 (`rsa`), derived from `label`."""

    def __init__(self, label, kind="ec"):
        self.kind = kind
        if kind == "ec":
            self.d = det_int(label, 320) % (EC_N - 1) + 1
            self.q = ec_mul(self.d, EC_G)
        else:
            p, q = det_prime(label + b" p", 1024), det_prime(label + b" q", 1024)
            self.n, self.e = p * q, 65537
            self.d = pow(self.e, -1, (p - 1) * (q - 1))

    def spki(self):
        if self.kind == "ec":
            pt = b"\x04" + self.q[0].to_bytes(32, "big") + self.q[1].to_bytes(32, "big")
            return d_seq(alg_id(OID_EC, d_oid(OID_P256)), d_bits(pt))
        return d_seq(alg_id(OID_RSA, D_NULL), d_bits(d_seq(d_int(self.n), d_int(self.e))))

    def sig_alg(self):
        """The AlgorithmIdentifier of this key's SHA-256 signatures."""
        if self.kind == "ec":
            return alg_id(OID_ECDSA_SHA256)
        return alg_id(OID_RSA_SHA256, D_NULL)

    def _em(self, digest):
        info = d_seq(alg_id(OID_SHA256, D_NULL), d_oct(digest))
        return int.from_bytes(b"\x00\x01" + b"\xff" * (256 - 3 - len(info)) + b"\x00" + info,
                              "big")

    def sign(self, data):
        """The signature value over SHA-256(data): ECDSA-Sig-Value DER or PKCS#1 v1.5."""
        h = sha256(data)
        if self.kind == "rsa":
            sig = pow(self._em(h), self.d, self.n).to_bytes(256, "big")
        else:
            z = int.from_bytes(h, "big")
            ctr = 0
            while True:
                k = det_int(self.d.to_bytes(32, "big") + h + b"%d" % ctr, 320) % (EC_N - 1) + 1
                r = ec_mul(k, EC_G)[0] % EC_N
                s = pow(k, -1, EC_N) * (z + r * self.d) % EC_N
                if r and s:
                    break
                ctr += 1
            sig = ecdsa_der(r, s)
        assert self.verify(data, sig), "generate.py: fresh signature does not verify"
        return sig

    def verify(self, data, sig):
        h = sha256(data)
        if self.kind == "rsa":
            return pow(int.from_bytes(sig, "big"), self.e, self.n) == self._em(h)
        r, s = ecdsa_parse(sig)
        if not (0 < r < EC_N and 0 < s < EC_N):
            return False
        w = pow(s, -1, EC_N)
        pt = ec_add(ec_mul(int.from_bytes(h, "big") * w % EC_N, EC_G), ec_mul(r * w % EC_N, self.q))
        return pt is not None and pt[0] % EC_N == r


def x509_name(cn):
    return d_seq(d_set(d_seq(d_oid(OID_CN), tlv(0x0C, cn.encode()))),
                 d_set(d_seq(d_oid(OID_O), tlv(0x0C, b"safe-pdf tests"))))


def ext(oid, value, critical=False):
    return d_seq(d_oid(oid), *((D_TRUE,) if critical else ()), d_oct(value))


KU_SIGN = ext(OID_KU, d_bits(b"\xc0", 6), True)          # digitalSignature, nonRepudiation
KU_ENCIPHER = ext(OID_KU, d_bits(b"\x20", 5), True)      # keyEncipherment only
KU_CA = ext(OID_KU, d_bits(b"\x06", 1), True)            # keyCertSign, cRLSign
BC_CA = ext(OID_BC, d_seq(D_TRUE), True)
BC_LEAF = ext(OID_BC, d_seq())
EKU_SERVER = ext(OID_EKU, d_seq(d_oid(OID_SERVER_AUTH)))


class Cert:
    """A certificate (`der`) with what CMS needs: subject/issuer names, serial, key."""

    def __init__(self, serial, subject, key, issuer=None, exts=(BC_LEAF, KU_SIGN),
                 period=VALID_PERIOD, sig_alg=None, spki=None):
        issuer = issuer or self   # (subject name, key) of the issuer; self: self-signed
        self.serial, self.subject, self.key = serial, x509_name(subject), key
        iname = self.subject if issuer is self else issuer.subject
        ikey = key if issuer is self else issuer.key
        alg = sig_alg or ikey.sig_alg()
        tbs = d_seq(d_ctx(0, d_int(2)), d_int(serial), alg, iname,
                    d_seq(tlv(0x17, period[0]), tlv(0x17, period[1])), self.subject,
                    spki or key.spki(), d_ctx(3, d_seq(*exts)))
        self.issuer_name = iname
        self.der = d_seq(tbs, alg, d_bits(ikey.sign(tbs)))


def attr(oid, value):
    return d_seq(d_oid(oid), d_set(value))


def cms_signed(signer, covered, certs=None, attrs=True, digest=None, content_type=OID_DATA,
               e_content_type=OID_DATA, sig_alg=None, digest_alg=OID_SHA256, ess=None,
               alter=None, sign_key=None, drop=()):
    """A detached CMS SignedData (DER) by `signer` (a `Cert`) over `covered`.
    `digest`: the messageDigest value (default SHA-256(covered)); `content_type`: the
    contentType attribute; `e_content_type`: eContentType; `sig_alg`: the SignerInfo's
    signatureAlgorithm (default the key's); `ess`: an extra signed attribute (ESS);
    `alter(list) -> list`: rewrite the attribute list *after* signing; `sign_key`: sign with
    another key; `drop`: attribute OIDs left out; `certs`: the bag (default [signer])."""
    al = []
    if attrs:
        al = [attr(OID_CONTENT_TYPE, d_oid(content_type)),
              attr(OID_SIGNING_TIME, tlv(0x17, SIGNING_TIME)),
              attr(OID_MESSAGE_DIGEST, d_oct(sha256(covered) if digest is None else digest))]
        if ess is not None:
            al.append(ess)
        al = [a for a in al if not any(a[2:2 + len(d_oid(o))] == d_oid(o) for o in drop)]
        signed_set = d_set(*al)
        sig = (sign_key or signer.key).sign(signed_set)
        if alter is not None:
            al = alter(al)
        sattrs = b"\xa0" + d_set(*al)[1:]
    else:
        sig = (sign_key or signer.key).sign(covered)
        sattrs = b""
    sinfo = d_seq(d_int(1), d_seq(signer.issuer_name, d_int(signer.serial)), alg_id(digest_alg),
                  sattrs, sig_alg or signer.key.sig_alg(), d_oct(sig))
    bag = b"".join(c.der for c in (certs if certs is not None else [signer]))
    sd = d_seq(d_int(1), d_set(alg_id(digest_alg)), d_seq(d_oid(e_content_type)),
               d_ctx(0, bag), d_set(sinfo))
    return d_seq(d_oid(OID_SIGNED_DATA), d_ctx(0, sd))


class Pki:
    """The keys and certificates of the signature files (built once)."""

    def __init__(self):
        self.root_key = Key(b"root")
        self.root = Cert(1, "safe-pdf adversarial test root", self.root_key, exts=(BC_CA, KU_CA))
        self.leaf = Cert(101, "safe-pdf adversarial signer", Key(b"leaf"), self.root)
        self.rsa = Cert(102, "safe-pdf adversarial RSA signer", Key(b"rsa", "rsa"), self.root)


_PKI = []


def pki():
    if not _PKI:
        _PKI.append(Pki())
    return _PKI[0]


def sig_body(subfilter=b"adbe.pkcs7.detached", byterange=None, contents=None, extra=b""):
    """The signature dictionary: `/ByteRange` the patchable mark (or `byterange` text, or left
    out when `False`), `/Contents` the placeholder (or `contents` text, or left out)."""
    br = b"" if byterange is False else b" /ByteRange " + (byterange or SIG_BR_MARK)
    ct = b"" if contents is False else b" /Contents " + (contents or SIG_TOKEN)
    return (b"<< /Type /Sig /Filter /Adobe.PPKLite /SubFilter /" + subfilter + br + ct +
            extra + b" /M (D:20261205000000Z) >>")


def stream_body(data, extra=b""):
    return b"<< /Length %d%s >>\nstream\n%s\nendstream" % (len(data), extra, data)


CONTENT_OK = b"BT /F1 14 Tf 20 120 Td (Pay 100 EUR to Alice) Tj ET"
CONTENT_EVIL = b"BT /F1 14 Tf 20 120 Td (Pay 1000000 EUR to Mallory) Tj ET"


def sig_base(over=None, page_contents=b"8 0 R", sig=None):
    """Objects {num: body} of the signed revision; `over` replaces or adds bodies."""
    objs = {
        1: b"<< /Type /Catalog /Pages 2 0 R /AcroForm << /Fields [ 4 0 R 10 0 R ] "
           b"/SigFlags 3 >> >>",
        2: b"<< /Type /Pages /Kids [ 3 0 R ] /Count 1 >>",
        3: b"<< /Type /Page /Parent 2 0 R /MediaBox [ 0 0 300 200 ] /Contents " +
           page_contents + b" /Resources << /Font << /F1 9 0 R >> >> "
           b"/Annots [ 4 0 R 10 0 R ] >>",
        4: b"<< /Type /Annot /Subtype /Widget /FT /Sig /T (Sig1) /V 5 0 R /Rect [ 0 0 0 0 ] "
           b"/F 132 /P 3 0 R >>",
        5: sig if sig is not None else sig_body(),
        7: b"<< /Producer (safe-pdf adversarial signature fixture) >>",
        8: stream_body(CONTENT_OK),
        9: b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
        10: b"<< /Type /Annot /Subtype /Widget /FT /Tx /T (Amount) /V (100) "
            b"/Rect [ 20 60 120 80 ] /P 3 0 R >>",
    }
    objs.update(over or {})
    return objs


def xref_section(out, ents, trailer):
    """Append a classic xref section for `ents` {num: (offset, gen, 'n'|'f')} and its
    trailer to `out`; return the xref offset."""
    xref = len(out)
    out += b"xref\n"
    nums = sorted(ents)
    runs = []
    for n in nums:
        if runs and runs[-1][-1] + 1 == n:
            runs[-1].append(n)
        else:
            runs.append([n])
    for r in runs:
        out += b"%d %d\n" % (r[0], len(r))
        for n in r:
            off, gen, kind = ents[n]
            out += b"%010d %05d %s \n" % (off, gen, kind)
    out += b"trailer\n<< " + trailer + b" >>\nstartxref\n%d\n%%%%EOF\n" % xref
    return xref


def rev0(objs, root=1):
    """Header, the objects in number order, one xref section (object 0 free) and trailer."""
    out = bytearray(HEADER)
    ents = {0: (0, 65535, b"f")}
    for n in sorted(objs):
        ents[n] = (len(out), 0, b"n")
        out += b"%d 0 obj\n%s\nendobj\n" % (n, objs[n])
    size = max(objs) + 1
    xref_section(out, ents, b"/Size %d /Root %d 0 R /Info 7 0 R" % (size, root))
    return bytes(out)


def last_startxref(data):
    return int(data.rsplit(b"startxref\n", 1)[1].split(b"\n")[0])


def update(data, objs=(), size=None, root=1, free=(), relist=(), prev=True, extra=b""):
    """Append an incremental update: `objs` [(num, body)], `free` object numbers (gen 1),
    `relist` [(num, offset)] entries listing an existing object at its old offset."""
    out = bytearray(data)
    ents = {}
    for n, body in objs:
        ents[n] = (len(out), 0, b"n")
        out += b"%d 0 obj\n%s\nendobj\n" % (n, body)
    for n in free:
        ents[n] = (0, 1, b"f")
    for n, off in relist:
        ents[n] = (off, 0, b"n")
    last = int(re.findall(rb"/Size (\d+)", data)[-1])
    size = size or max([last] + [n + 1 for n in ents])
    tr = b"/Size %d /Root %d 0 R /Info 7 0 R" % (size, root) + extra
    if prev:
        tr += b" /Prev %d" % last_startxref(data)
    xref_section(out, ents, tr)
    return bytes(out)


def obj_offset(data, n):
    """Offset of the first `n 0 obj` header."""
    return data.index(b"\n%d 0 obj\n" % n) + 1


def default_ranges(a, b, c, size):
    return b"[0 %d %d %d]" % (a, b, c), [(0, a), (b, c)]


def signed(objs=None, signer=None, ranges=default_ranges, root=1, **cms_kw):
    """Sign the revision `rev0(objs)`: patch the ByteRange (`ranges(a, b, c, size)` gives its
    text and the byte ranges the signature covers), sign those bytes with `cms_signed` and
    fill `/Contents`. Returns (bytes, a, b) with [a, b) the /Contents token."""
    data = rev0(objs if objs is not None else sig_base(), root)
    a = data.index(SIG_TOKEN)
    b = a + len(SIG_TOKEN)
    text, rs = ranges(a, b, len(data) - b, len(data))
    if SIG_BR_MARK in data:
        i = data.index(SIG_BR_MARK)
        assert len(text) <= SIG_BR_W
        data = data[:i] + text.ljust(SIG_BR_W) + data[i + SIG_BR_W:]
    covered = b"".join(data[s:s + n] for s, n in rs)
    cms = cms_signed(signer or pki().leaf, covered, **cms_kw)
    return fill_contents(data, a, b, cms), a, b


def fill_contents(data, a, b, der):
    hx = der.hex().encode()
    assert len(hx) <= 2 * SIG_PH, "generate.py: signature larger than the placeholder"
    token = b"<" + hx.ljust(2 * SIG_PH, b"0") + b">"
    return data[:a] + token + data[b:]


def hole(data, a, b, text):
    """Replace the /Contents token [a, b) with `text` padded with spaces (same length)."""
    assert len(text) <= b - a
    return data[:a] + text.ljust(b - a) + data[b:]


def sig_der(data, a, b):
    return bytes.fromhex(data[a + 1:b - 1].decode()).rstrip(b"\x00")


# --- control

def sig_control():
    return signed()[0]


def sig_control_cades():
    p = pki()
    ess = attr(OID_ESS_V2, d_seq(d_seq(d_seq(d_oct(sha256(p.rsa.der))))))
    return signed(sig_base({5: sig_body(b"ETSI.CAdES.detached")}), p.rsa, ess=ess)[0]


# --- USF: /Contents or /ByteRange missing, empty, null or of the wrong type

def sig_usf_contents_missing():
    """The /Contents key and its token blanked out (spaces)."""
    data, a, b = signed()
    k = data.rindex(b"/Contents ", 0, a)
    return hole(data, k, b, b"")


def sig_usf_contents_null():
    data, a, b = signed()
    return hole(data, a, b, b"null")


def sig_usf_contents_empty():
    """/Contents <> with a ByteRange whose gap is exactly the empty token."""
    data = rev0(sig_base({5: sig_body(contents=b"<>")}))
    a = data.index(b"/Contents <>") + 10
    b = a + 2
    i = data.index(SIG_BR_MARK)
    data = data[:i] + (b"[0 %d %d %d]" % (a, b, len(data) - b)).ljust(SIG_BR_W) + \
        data[i + SIG_BR_W:]
    return data


def sig_usf_contents_string():
    """The real signature as a literal string (wrong type) in the hole."""
    data, a, b = signed()
    der = sig_der(data, a, b)
    lit = b"(" + der.replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)") \
        .replace(b"\r", b"\\r").replace(b"\n", b"\\n") + b")"
    return hole(data, a, b, lit)


def sig_usf_contents_indirect():
    """The hole says /Contents 11 0 R; object 11 (a later revision) holds the real token."""
    data, a, b = signed()
    der = sig_der(data, a, b)
    data = hole(data, a, b, b"11 0 R")
    return update(data, [(11, b"<" + der.hex().encode() + b">")], size=12)


def sig_usf_byterange_missing():
    return signed(sig_base({5: sig_body(byterange=False)}))[0]


def sig_usf_byterange_empty():
    return signed(ranges=lambda a, b, c, n: (b"[]", [(0, a), (b, c)]))[0]


def sig_usf_byterange_null():
    return signed(ranges=lambda a, b, c, n: (b"null", [(0, a), (b, c)]))[0]


def sig_usf_byterange_string():
    return signed(ranges=lambda a, b, c, n: (b"(0 %d %d %d)" % (a, b, c), [(0, a), (b, c)]))[0]


def sig_usf_byterange_reals():
    return signed(ranges=lambda a, b, c, n: (b"[0 %d.0 %d %d]" % (a, b, c),
                                             [(0, a), (b, c)]))[0]


def sig_usf_v_direct():
    """/V is the signature dictionary itself (direct), not a reference."""
    objs = sig_base()
    sd = objs.pop(5)
    objs[4] = objs[4].replace(b"/V 5 0 R", b"/V " + sd)
    return signed(objs)[0]


# --- ISA: a later revision replaces the content

def sig_isa_new_page():
    data = sig_control()
    return update(data, [
        (2, b"<< /Type /Pages /Kids [ 11 0 R ] /Count 1 >>"),
        (11, b"<< /Type /Page /Parent 2 0 R /MediaBox [ 0 0 300 200 ] /Contents 12 0 R "
             b"/Resources << /Font << /F1 9 0 R >> >> /Annots [ 4 0 R 10 0 R ] >>"),
        (12, stream_body(CONTENT_EVIL))], size=13)


def sig_isa_no_xref():
    """Object 8 redefined after %%EOF with no cross-reference section and no new startxref
    (Mladenov et al.'s ISA variant for readers that scan for objects)."""
    data = sig_control()
    return data + b"8 0 obj\n" + stream_body(CONTENT_EVIL) + b"\nendobj\n"


def sig_isa_stale_startxref():
    """A complete incremental update (object 8, xref section, trailer with /Prev) whose final
    startxref still points at the signed revision's xref: a reader that follows startxref
    never sees the update, a reader that scans for objects does."""
    data = sig_control()
    upd = update(data, [(8, stream_body(CONTENT_EVIL))])
    return upd[:upd.rindex(b"startxref\n")] + b"startxref\n%d\n%%%%EOF\n" % last_startxref(data)


def sig_isa_detached_xref():
    """A complete new revision whose xref has no /Prev: the signed revision is no longer part
    of the file's chain."""
    data = sig_control()
    out = bytearray(data)
    ents = {0: (0, 65535, b"f")}
    for n in [1, 2, 3, 4, 5, 7, 9, 10]:
        ents[n] = (obj_offset(data, n), 0, b"n")
    ents[8] = (len(out), 0, b"n")
    out += b"8 0 obj\n" + stream_body(CONTENT_EVIL) + b"\nendobj\n"
    xref_section(out, ents, b"/Size 11 /Root 1 0 R /Info 7 0 R")
    return bytes(out)


# --- SWA: the signed bytes still verify while the displayed document differs

def sig_swa_hole_object():
    """The /Contents token closed early; inside the rest of the hole (a comment for the
    signature dictionary's parse) a new text field object 10; a new xref points at it."""
    data, a, b = signed()
    der = sig_der(data, a, b)
    evil = (b"10 0 obj << /Type /Annot /Subtype /Widget /FT /Tx /T (Amount) /V (1000000) "
            b"/Rect [ 20 60 120 80 ] /P 3 0 R >> endobj")
    tok = b"<" + der.hex().encode() + b">%"
    text = tok + b" " + evil
    data = hole(data, a, b, text)
    data = data[:b - 1] + b"\n" + data[b:]     # end the comment inside the hole
    out = bytearray(data)
    xref_section(out, {10: (a + len(tok) + 1, 0, b"n")},
                 b"/Size 11 /Root 1 0 R /Info 7 0 R /Prev %d" % last_startxref(data))
    return bytes(out)


def sig_swa_sigdict_moved():
    """A later revision re-declares the signature dictionary (same ByteRange, same /Contents)
    elsewhere and replaces the page content."""
    data, a, b = signed()
    i = obj_offset(data, 5)
    body = data[data.index(b"<<", i):data.index(b"\nendobj\n", i)]
    return update(data, [(5, body), (8, stream_body(CONTENT_EVIL))])


# --- Shadow attacks: the signed revision already holds what a later small update reveals

def shadow_objs():
    """Page content [8 6]: 8 the evil text, 6 an overlay (white box, the harmless text)."""
    overlay = b"1 g 0 0 300 200 re f 0 g " + CONTENT_OK
    return sig_base({8: stream_body(CONTENT_EVIL), 6: stream_body(overlay)},
                    page_contents=b"[ 8 0 R 6 0 R ]")


def sig_shadow_hide():
    """Hide: the update rewrites the page without the overlay."""
    data = signed(shadow_objs())[0]
    page = sig_base()[3]
    return update(data, [(3, page)])


def sig_shadow_hide_free():
    """Hide through the xref only: the update frees the overlay object."""
    data = signed(shadow_objs())[0]
    return update(data, free=[6])


def sig_shadow_replace():
    """Replace: the update redefines font 9 with a /Differences encoding that swaps the
    digits shown ('1' shows '9', '0' shows '9')."""
    data = signed()[0]
    font = (b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding << /Type /Encoding "
            b"/BaseEncoding /WinAnsiEncoding /Differences [ 48 /nine 49 /nine ] >> >>")
    return update(data, [(9, font)])


def sig_shadow_hide_replace():
    """Hide-and-replace: the signed revision holds an unused content stream 11 (the evil
    text); the update only points the page at it."""
    data = signed(sig_base({11: stream_body(CONTENT_EVIL)}))[0]
    return update(data, [(3, sig_base(page_contents=b"11 0 R")[3])])


def sig_shadow_root_swap():
    """Hide-and-replace through the trailer: the signed revision holds a second, unused
    document (catalog 11, pages 12, page 13, content 14); the update is an xref section that
    lists object 11 again at its old offset and a trailer whose /Root is 11. No object
    changes value."""
    objs = sig_base({
        11: b"<< /Type /Catalog /Pages 12 0 R /AcroForm << /Fields [ 4 0 R 10 0 R ] "
            b"/SigFlags 3 >> >>",
        12: b"<< /Type /Pages /Kids [ 13 0 R ] /Count 1 >>",
        13: b"<< /Type /Page /Parent 12 0 R /MediaBox [ 0 0 300 200 ] /Contents 14 0 R "
            b"/Resources << /Font << /F1 9 0 R >> >> /Annots [ 4 0 R 10 0 R ] >>",
        14: stream_body(CONTENT_EVIL)})
    data = signed(objs)[0]
    return update(data, relist=[(11, obj_offset(data, 11))], size=15, root=11)


# --- Incremental tampering after signing

def sig_tamper_annot():
    data = sig_control()
    return update(data, [
        (3, sig_base()[3].replace(b"10 0 R ]", b"10 0 R 11 0 R ]")),
        (11, b"<< /Type /Annot /Subtype /Text /Rect [ 200 150 220 170 ] /Contents (void) >>")],
        size=12)


def sig_tamper_field():
    data = sig_control()
    return update(data, [(10, sig_base()[10].replace(b"(100)", b"(1000000)"))])


def sig_tamper_content():
    return update(sig_control(), [(8, stream_body(CONTENT_EVIL))])


def sig_tamper_xrefstream():
    """The update is a cross-reference stream (object 11) replacing the content 8."""
    data = sig_control()
    out = bytearray(data)
    off8 = len(out)
    out += b"8 0 obj\n" + stream_body(CONTENT_EVIL) + b"\nendobj\n"
    off11 = len(out)
    rows = struct.pack(">BIH", 1, off8, 0) + struct.pack(">BIH", 1, off11, 0)
    out += (b"11 0 obj\n" + stream_body(rows, b" /Type /XRef /Size 12 /W [ 1 4 2 ] "
            b"/Index [ 8 1 11 1 ] /Root 1 0 R /Info 7 0 R /Prev %d" % last_startxref(data)) +
            b"\nendobj\n")
    out += b"startxref\n%d\n%%%%EOF\n" % off11
    return bytes(out)


def sig_tamper_inplace():
    data = sig_control()
    i = data.index(b"(Pay 100 EUR")
    return data[:i] + b"(Pay 900 EUR" + data[i + 12:]


def sig_tamper_two_updates():
    data = update(sig_control(), [(10, sig_base()[10].replace(b"(100)", b"(1000000)"))])
    return update(data, [(8, stream_body(CONTENT_EVIL))])


# --- ByteRange tricks (the signature verifies over the bytes the ByteRange names)

def sig_br_hole_shifted():
    """The gap starts one byte after the token: '<' is covered, the gap runs past '>'."""
    return signed(ranges=lambda a, b, c, n: (b"[0 %d %d %d]" % (a + 1, b + 1, c - 1),
                                             [(0, a + 1), (b + 1, c - 1)]))[0]


def sig_br_hole_wider():
    """The gap also swallows the '/Contents ' key before the token."""
    return signed(ranges=lambda a, b, c, n: (b"[0 %d %d %d]" % (a - 10, b, c),
                                             [(0, a - 10), (b, c)]))[0]


def sig_br_overlap():
    """The second range starts before the end of the first (b < a)."""
    return signed(ranges=lambda a, b, c, n: (b"[0 %d %d %d]" % (a, a - 100, n - (a - 100)),
                                             [(0, a), (a - 100, n - (a - 100))]))[0]


def sig_br_negative():
    return signed(ranges=lambda a, b, c, n: (b"[0 %d -%d %d]" % (a, b, c),
                                             [(0, a), (b, c)]))[0]


def sig_br_extra_ranges():
    """Six numbers: three ranges, the third repeating the start of the file."""
    return signed(ranges=lambda a, b, c, n: (b"[0 %d %d %d 0 100]" % (a, b, c),
                                             [(0, a), (b, c), (0, 100)]))[0]


def sig_br_start():
    return signed(ranges=lambda a, b, c, n: (b"[16 %d %d %d]" % (a - 16, b, c),
                                             [(16, a - 16), (b, c)]))[0]


def sig_br_past_eof():
    return signed(ranges=lambda a, b, c, n: (b"[0 %d %d %d]" % (a, b, c + 100),
                                             [(0, a), (b, c + 100)]))[0]


def sig_br_mid_revision():
    """The covered prefix stops before the trailer (it ends mid-revision)."""
    return signed(ranges=lambda a, b, c, n: (b"[0 %d %d %d]" % (a, b, c - 40),
                                             [(0, a), (b, c - 40)]))[0]


def sig_br_inner_eof():
    """The covered prefix ends with a '%%EOF' line inside a stream of the signed revision
    (a fake 'startxref 0' before it): it ends like a revision but is not one."""
    fake = b"% startxref\n0\n%%EOF\n"
    objs = sig_base({6: stream_body(fake)})
    # object 6 comes after 5 (the signature), and signing moves no byte: the prefix ends
    # inside object 6's data
    end = rev0(objs).index(fake) + len(fake)
    return signed(objs, ranges=lambda a, b, c, n: (b"[0 %d %d %d]" % (a, b, end - b),
                                                   [(0, a), (b, end - b)]))[0]


def sig_br_trailing_junk():
    """Bytes past the covered end that are not a revision (a comment line after %%EOF)."""
    return sig_control() + b"% appended after signing: not covered\n"


def sig_br_indirect():
    """/ByteRange 11 0 R; a later revision redefines object 11 to cover the whole file."""
    objs = sig_base({5: sig_body(byterange=b"11 0 R"), 11: SIG_BR_MARK})
    data = rev0(objs)
    a = data.index(SIG_TOKEN)
    b = a + len(SIG_TOKEN)
    c = len(data) - b
    i = data.index(SIG_BR_MARK)
    data = data[:i] + (b"[0 %d %d %d]" % (a, b, c)).ljust(SIG_BR_W) + data[i + SIG_BR_W:]
    data = fill_contents(data, a, b, cms_signed(pki().leaf, data[:a] + data[b:]))
    data = update(data, [(8, stream_body(CONTENT_EVIL))])
    # the final update's /ByteRange covers the file including itself: fixed-width text, so
    # a trial with 0 gives the final length
    br = lambda total: (b"[0 %d %d %d]" % (a, b, total - b)).ljust(SIG_BR_W)
    return update(data, [(11, br(len(update(data, [(11, br(0))]))))])


# --- Certificate tricks (the cryptography holds; the chain does not)

def leaf_with(serial, **kw):
    return Cert(serial, "safe-pdf adversarial signer %d" % serial, Key(b"leaf"), pki().root, **kw)


def sig_cert_expired():
    return signed(signer=leaf_with(201, period=EXPIRED_PERIOD))[0]


def sig_cert_not_yet_valid():
    return signed(signer=leaf_with(202, period=FUTURE_PERIOD))[0]


def sig_cert_keyusage():
    return signed(signer=leaf_with(203, exts=(BC_LEAF, KU_ENCIPHER)))[0]


def sig_cert_eku():
    return signed(signer=leaf_with(204, exts=(BC_LEAF, KU_SIGN, EKU_SERVER)))[0]


def sig_cert_self_signed():
    s = Cert(205, "safe-pdf adversarial self-signed signer", Key(b"mallory"))
    return signed(signer=s)[0]


def sig_cert_fake_root():
    """A self-signed root with the anchor's subject name (another key) in the bag, and a leaf
    it issued."""
    fake = Cert(1, "safe-pdf adversarial test root", Key(b"mallory root"), exts=(BC_CA, KU_CA))
    s = Cert(206, "safe-pdf adversarial signer", Key(b"leaf"), fake)
    return signed(signer=s, certs=[s, fake])[0]


def sig_cert_not_ca():
    """An intermediate without the CA flag issues the signer."""
    mid = Cert(207, "safe-pdf adversarial intermediate", Key(b"intermediate"), pki().root)
    s = Cert(208, "safe-pdf adversarial signer", Key(b"leaf"), mid)
    return signed(signer=s, certs=[s, mid])[0]


def sig_cert_alg_rsa_label():
    """The signer certificate is signed by the (EC) root with ECDSA but labelled
    sha256WithRSAEncryption (inner and outer AlgorithmIdentifier)."""
    return signed(signer=leaf_with(209, sig_alg=alg_id(OID_RSA_SHA256, D_NULL)))[0]


def sig_cert_spki_confusion():
    """The signer certificate's SubjectPublicKeyInfo says rsaEncryption around the EC point."""
    k = Key(b"leaf")
    pt = k.spki()[-65:]
    spki = d_seq(alg_id(OID_RSA, D_NULL), d_bits(pt))
    return signed(signer=leaf_with(210, spki=spki))[0]


# --- Signature algorithm confusion (SignerInfo)

def sig_oid_ecdsa_on_rsa():
    """RSA signer, PKCS#1 v1.5 signature value, SignerInfo says ecdsa-with-SHA256."""
    return signed(signer=pki().rsa, sig_alg=alg_id(OID_ECDSA_SHA256))[0]


def sig_oid_rsa_on_ecdsa():
    """EC signer, ECDSA signature value, SignerInfo says sha256WithRSAEncryption."""
    return signed(sig_alg=alg_id(OID_RSA_SHA256, D_NULL))[0]


# --- Digest and signed-attribute mismatches

def sig_attr_wrong_digest():
    return signed(digest=sha256(b"another document"))[0]


def sig_attr_altered():
    """signingTime changed after the attributes were signed."""
    def alter(al):
        return [x.replace(SIGNING_TIME, b"251205000000Z") for x in al]
    return signed(alter=alter)[0]


def sig_attr_content_type():
    """contentType attribute id-signedData, eContentType id-data."""
    return signed(content_type=OID_SIGNED_DATA)[0]


def sig_attr_econtent_type():
    """eContentType and contentType both id-signedData (not id-data)."""
    return signed(content_type=OID_SIGNED_DATA, e_content_type=OID_SIGNED_DATA)[0]


def sig_attr_no_digest():
    return signed(drop=(OID_MESSAGE_DIGEST,))[0]


def sig_attr_digest_alg():
    """digestAlgorithm SHA-384, messageDigest and signature over SHA-256."""
    return signed(digest_alg=OID_SHA384)[0]


def sig_ess_wrong_cert():
    """ETSI.CAdES.detached whose ESS signing-certificate-v2 hashes another certificate."""
    p = pki()
    ess = attr(OID_ESS_V2, d_seq(d_seq(d_seq(d_oct(sha256(p.leaf.der))))))
    return signed(sig_base({5: sig_body(b"ETSI.CAdES.detached")}), p.rsa, ess=ess)[0]


def sig_key_swap():
    """Signed with another key; the bag's signer certificate (same issuer and serial) holds
    the real signer's key."""
    return signed(sign_key=Key(b"mallory"))[0]


def sig_root_der():
    return pki().root.der


SIG_FILES = {
    "sig-root.der": sig_root_der,
    "sig-control.pdf": sig_control,
    "sig-control-cades.pdf": sig_control_cades,
    "sig-usf-contents-missing.pdf": sig_usf_contents_missing,
    "sig-usf-contents-null.pdf": sig_usf_contents_null,
    "sig-usf-contents-empty.pdf": sig_usf_contents_empty,
    "sig-usf-contents-string.pdf": sig_usf_contents_string,
    "sig-usf-contents-indirect.pdf": sig_usf_contents_indirect,
    "sig-usf-byterange-missing.pdf": sig_usf_byterange_missing,
    "sig-usf-byterange-empty.pdf": sig_usf_byterange_empty,
    "sig-usf-byterange-null.pdf": sig_usf_byterange_null,
    "sig-usf-byterange-string.pdf": sig_usf_byterange_string,
    "sig-usf-byterange-reals.pdf": sig_usf_byterange_reals,
    "sig-usf-v-direct.pdf": sig_usf_v_direct,
    "sig-isa-new-page.pdf": sig_isa_new_page,
    "sig-isa-no-xref.pdf": sig_isa_no_xref,
    "sig-isa-stale-startxref.pdf": sig_isa_stale_startxref,
    "sig-isa-detached-xref.pdf": sig_isa_detached_xref,
    "sig-swa-hole-object.pdf": sig_swa_hole_object,
    "sig-swa-sigdict-moved.pdf": sig_swa_sigdict_moved,
    "sig-shadow-hide.pdf": sig_shadow_hide,
    "sig-shadow-hide-free.pdf": sig_shadow_hide_free,
    "sig-shadow-replace.pdf": sig_shadow_replace,
    "sig-shadow-hide-replace.pdf": sig_shadow_hide_replace,
    "sig-shadow-root-swap.pdf": sig_shadow_root_swap,
    "sig-tamper-annot.pdf": sig_tamper_annot,
    "sig-tamper-field.pdf": sig_tamper_field,
    "sig-tamper-content.pdf": sig_tamper_content,
    "sig-tamper-xrefstream.pdf": sig_tamper_xrefstream,
    "sig-tamper-inplace.pdf": sig_tamper_inplace,
    "sig-tamper-two-updates.pdf": sig_tamper_two_updates,
    "sig-br-hole-shifted.pdf": sig_br_hole_shifted,
    "sig-br-hole-wider.pdf": sig_br_hole_wider,
    "sig-br-overlap.pdf": sig_br_overlap,
    "sig-br-negative.pdf": sig_br_negative,
    "sig-br-extra-ranges.pdf": sig_br_extra_ranges,
    "sig-br-start.pdf": sig_br_start,
    "sig-br-past-eof.pdf": sig_br_past_eof,
    "sig-br-mid-revision.pdf": sig_br_mid_revision,
    "sig-br-inner-eof.pdf": sig_br_inner_eof,
    "sig-br-trailing-junk.pdf": sig_br_trailing_junk,
    "sig-br-indirect.pdf": sig_br_indirect,
    "sig-cert-expired.pdf": sig_cert_expired,
    "sig-cert-not-yet-valid.pdf": sig_cert_not_yet_valid,
    "sig-cert-keyusage.pdf": sig_cert_keyusage,
    "sig-cert-eku.pdf": sig_cert_eku,
    "sig-cert-self-signed.pdf": sig_cert_self_signed,
    "sig-cert-fake-root.pdf": sig_cert_fake_root,
    "sig-cert-not-ca.pdf": sig_cert_not_ca,
    "sig-cert-alg-rsa-label.pdf": sig_cert_alg_rsa_label,
    "sig-cert-spki-confusion.pdf": sig_cert_spki_confusion,
    "sig-oid-ecdsa-on-rsa.pdf": sig_oid_ecdsa_on_rsa,
    "sig-oid-rsa-on-ecdsa.pdf": sig_oid_rsa_on_ecdsa,
    "sig-attr-wrong-digest.pdf": sig_attr_wrong_digest,
    "sig-attr-altered.pdf": sig_attr_altered,
    "sig-attr-content-type.pdf": sig_attr_content_type,
    "sig-attr-econtent-type.pdf": sig_attr_econtent_type,
    "sig-attr-no-digest.pdf": sig_attr_no_digest,
    "sig-attr-digest-alg.pdf": sig_attr_digest_alg,
    "sig-ess-wrong-cert.pdf": sig_ess_wrong_cert,
    "sig-key-swap.pdf": sig_key_swap,
}

# Files whose CMS `--check` cross-checks with `openssl cms -verify -noverify` when OpenSSL is
# installed (an independent check of the DER/CMS/ECDSA/RSA code above).
SIG_OPENSSL = ["sig-control.pdf", "sig-control-cades.pdf", "sig-tamper-annot.pdf"]


# Files with no cross-reference data (repair path only): `--check` verifies that instead.
REPAIR_ONLY = {"objstm-n-overflow.pdf", "objstm-dup-claim.pdf", "objstm-nested.pdf",
               "objstm-huge-n.pdf"}


FILES = {
    "minimal-valid.pdf": minimal_valid,
    "xref-prev-cycle.pdf": xref_prev_cycle,
    "xref-prev-self.pdf": xref_prev_self,
    "length-self-ref.pdf": length_self_ref,
    "length-mutual.pdf": length_mutual,
    "pages-kids-cycle.pdf": pages_kids_cycle,
    "xobject-recursive.pdf": xobject_recursive,
    "xobject-mutual.pdf": xobject_mutual,
    "xobject-fanout.pdf": xobject_fanout,
    "objstm-self-container.pdf": objstm_self_container,
    "deep-nesting.pdf": deep_nesting,
    "objstm-n-overflow.pdf": objstm_n_overflow,
    "objstm-dup-claim.pdf": objstm_dup_claim,
    "objstm-nested.pdf": objstm_nested,
    "objstm-huge-n.pdf": objstm_huge_n,
}

# The long-structure files (task 13.5), checked like the others plus: every type-2 xref entry
# names a member of a Flate object stream, every Flate stream round-trips, and the SHA-256 in
# MANIFEST.
LONG_FILES = {
    "long-path.pdf": long_path,
    "long-stroke.pdf": long_stroke,
    "long-stroke-shading.pdf": long_stroke_shading,
    "long-stroke-tiling.pdf": long_stroke_tiling,
    "long-stroke-dashed.pdf": long_stroke_dashed,
    "long-stroke-dashed-solid.pdf": long_stroke_dashed_solid,
    "long-stroked-text.pdf": long_stroked_text,
    "wide-dict.pdf": wide_dict,
    "wide-inline-dict.pdf": wide_inline_dict,
    "clip-stack.pdf": clip_stack,
    "full-fills.pdf": full_fills,
    "page-tree-kids.pdf": page_tree_kids,
    "objstm-pages.pdf": objstm_pages,
    "many-revisions.pdf": many_revisions,
    "lookups-font.pdf": lookups_font,
    "lookups-font-indirect.pdf": lookups_font_indirect,
    "lookups-xobject.pdf": lookups_xobject,
    "lookups-extgstate.pdf": lookups_extgstate,
    "lookups-colorspace.pdf": lookups_colorspace,
    "distinct-fonts.pdf": distinct_fonts,
    "dests-names.pdf": dests_names,
    "dests-name-tree.pdf": dests_name_tree,
    "objstm-annots.pdf": objstm_annots,
    "objstm-cache.pdf": objstm_cache,
    "objstm-redecode.pdf": objstm_redecode,
    "objstm-overshare.pdf": objstm_overshare,
    "flat-outline.pdf": flat_outline,
    "unclosed-brackets.pdf": unclosed_brackets,
    "long-number-box.pdf": long_number_box,
    "long-number-content.pdf": long_number_content,
    "long-number-huge.pdf": long_number_huge,
}
FILES.update(LONG_FILES)
FILES.update(SIG_FILES)

# `sha256  size  name` of every generated file (as the bombs corpus' MANIFEST). `--check`
# compares each file with the generator output and with this table; after a deliberate change,
# regenerate and paste the table the generator prints.
MANIFEST = """
778468f298d016180793a9c35f5e4a388a574187d067cd13bb9d7a9d9e5cce0c  28391  clip-stack.pdf
8c23d3dfbf834ad6114209146baaf3177d245235eb1b37ccfb99aa57176f76f7  200443  deep-nesting.pdf
794bf8fc58c5b1e3a003167305a853a13d75e4f5f74c4608c813ae0de72ece6b  135852  dests-name-tree.pdf
f916fef48ad6f0bd7473d8f025d3774c915eb6eb4c74437009317add22cce8d1  142395  dests-names.pdf
266b24619ba01840c1606002dfbbce2d64c9f3bf1affd8837f916d3bc8b5f08d  440810  distinct-fonts.pdf
ef5f4cace487b6400ff6dc27be6c3dc5d0407c2cab9345925543fe2012f892c6  426538  flat-outline.pdf
e7c184941a0dd9325b50c3a7a6c306ed75ad916ce73df6ed28855dcbf68d08ec  1614  full-fills.pdf
7afdbcaaa51d3a803ef7cb7b6e1ed64bd67a2da001b7fc14cca2b1b191589320  550  length-mutual.pdf
842b85a6b99e09eb976766fb1858841e1eb4eb2d89d1dc7488d00e09029a9465  590  length-self-ref.pdf
bb6c2fccf3e0da67bb478bf3212d5c35ed812bc620789025e94b8c58491b3923  783  long-number-box.pdf
c6f2a20b6fa71e601c3b0702322a7f010106d71054a1dcddae22faf0def6d578  785  long-number-content.pdf
39dff7b16a06d2e6684246712d2c43341e7b0f247b630d7d58e22a3159b57c29  4000493  long-number-huge.pdf
68cf4debd248b76b3123a9b1a24615b540764aed779c7b390833332c1a077a6d  71284  long-path.pdf
2555c09270ef7ef559bdf79fc5e5deedbd8dbcc6bcf3375ff7c58bb9c3415622  71298  long-stroke-dashed-solid.pdf
d37d8bfd3fc6426548e3a2f438c372ffb69081c0cc424ce10d032f03e5bc1eed  71302  long-stroke-dashed.pdf
9b399ef6dcccd714fb13dd9c15843cc4f8d826cecda2c26d5bd8d1aee21d4d6c  71377  long-stroke-shading.pdf
35817bdfe528bf16cc1e64c193aa467e57c6500fed2e3464f8571cef0d095112  71463  long-stroke-tiling.pdf
8a1830b0c01a285c9def4c1a458ee1925ee813b218c1ee70eac82667a70e225c  71284  long-stroke.pdf
648567032b65cd62420d16206417aa1808ea3a95ac4160d6cca9b286ed623f2d  1232  long-stroked-text.pdf
46012538664dbe371e0e2cd637a5f4374361b8634c8832741230854d57a691cf  155221  lookups-colorspace.pdf
6c459ce94ae7997f7a512b889dea8119789b00f2548c56714b2f617b692b659b  160130  lookups-extgstate.pdf
7a0c9f39af671babf24276ed31b19ac2d298bb2a118b6abea9910dc1ad459c64  156757  lookups-font-indirect.pdf
01526796bee98a2a07149e508e707a9956dd29e67769134a3408b6d6ff036bd0  156762  lookups-font.pdf
523ee84c2b47660fc35e78de8fb1f7015050bb2cb05b41076cf542a371d9847b  149026  lookups-xobject.pdf
18ed504b49dc7a8fb8b09ed223e4a05f3b2971b828eb9e91ca6d8d0401653633  590380  many-revisions.pdf
051e33086b33287a6f147b65dd61f99f1f269ec90bce4a6ba9bdafd4de4c4d84  587  minimal-valid.pdf
482efa3404cded4eee3b38619c8f8eec1e0288d011bb0c242851f690a118fa25  55092  objstm-annots.pdf
3368d8010ad8d858887f937848cd2ff3c7e99d4b20eb715a33907aa00837c8ed  148630  objstm-cache.pdf
31e51495eb527f5fac624fe9fbce925887260bcf2ba67d555bca5bb83280ff55  428  objstm-dup-claim.pdf
71dfbad2cc405915967dfd64b25c7ff512a10cbeb81865f50adeb255f9fd608f  369  objstm-huge-n.pdf
ea84aea344b6d346689ca3c216df24ae9ce99c5758be800964ebb38b99e204c9  276  objstm-n-overflow.pdf
d3c8f9ffc428f7a205fdb080c67645f15dad5832d7bf8a1ef65a4f5a45d54c7a  527  objstm-nested.pdf
b6e80ab4b1b9b5042c5b60f0eddd6ed364d3bfd26dcc11ccc48651b0f68ddd44  39756  objstm-overshare.pdf
db63fb1905e2170f4ff65fec7b8c0514031507f36cc87090edd53309ac5d22c6  75510  objstm-pages.pdf
6c990982dc46a5a6f3fefc6d79912dffb6f98470ca481066463d5dba11914cc9  153354  objstm-redecode.pdf
91dcdb06dec2ad7dd9841f2b59ddb33902f483fcbe89b63b253dcc7f3b3a41ea  378  objstm-self-container.pdf
276a8e2e1b8f8c2c396c8091e7b5ac2b1ba06ad2d47871f68608019dda72af96  295086  page-tree-kids.pdf
b02a01238508b0ca2d7277a31c4c2477704e8862c0da649773f4284c5659fb4c  593  pages-kids-cycle.pdf
87bf84a8c0547c6db90a4a638a29113f0bede6efe4b10c411e22e6c9025fc5ca  4062  sig-attr-altered.pdf
6f2dff8526eab47bcff756ad9dbb047fc5d7967c6382115f26d2f6298c78cf65  4062  sig-attr-content-type.pdf
4034331ea9357028e85f68bc829a0a552851bf9622d7a8639504a77a57de2c18  4062  sig-attr-digest-alg.pdf
0ab4568d32a0b400bcc1bf04ffa8315c9a2f6be2703b7acfe891dd814c046358  4062  sig-attr-econtent-type.pdf
fe347c72656b75583642576544cc1d72f1de373cd72c260da52297271e33ddfe  4062  sig-attr-no-digest.pdf
1778576a669b978a1200468d81eac365354aaeac2a356847aec6dde19b35d30c  4062  sig-attr-wrong-digest.pdf
c31bde78f22a436cfa05e2a767654cd5c16b22fdeb9acc185b4a612eaedf25e4  4062  sig-br-extra-ranges.pdf
fb0c1a20ddb36f4d1f3daf67545d64f18825505528917549f28edbe413a6fd63  4062  sig-br-hole-shifted.pdf
abeee074a1f3938d7683ab62fc5b82dbcd17c875f27f57336e489fa76c845dc8  4062  sig-br-hole-wider.pdf
a9721436abba1db9127dd224087d92591458e0d2ad0903073184eca270099a19  4494  sig-br-indirect.pdf
73aaa38c84ad1d522b6bcaafbfe0a949ed3a4a5ab20d6f1319a2ffb27d75d23b  4149  sig-br-inner-eof.pdf
bf8264b3b045a4fa227e271f96cafaae07a7fa75fc1eebcbb07bf3059ac40249  4062  sig-br-mid-revision.pdf
520cdcddb2a1f236dbf598012bbe707f4a1dcc9aacc7bc2040e023da2ca642bd  4062  sig-br-negative.pdf
79a2be5bdb3a55b3cd478927f2b790aff737e7e8f34c8b1d4b26111ec804dd37  4062  sig-br-overlap.pdf
9a92373c96897d016f47767a1df3fcec130fa1359b0ce8025dee482fa7178790  4062  sig-br-past-eof.pdf
b3162d14a3548fe13628c26d16d762e768852360f10daad4a89e3dd30f559a77  4062  sig-br-start.pdf
07583cc84d2d70861b1aa3186bcd2c14442cbac16eeb8c620e165c5a9623e0df  4100  sig-br-trailing-junk.pdf
f2fdf7953a196e973a0cd60b8ed018eeba7dbd6b0283e8b70b0e63d37618b79b  4062  sig-cert-alg-rsa-label.pdf
19a4627001d240227710625373c96b692c7a2b9dc4eb0b404f6ee25c0468d64e  4062  sig-cert-eku.pdf
d640f8d87f7f94e3ce2e571c6b48952f0578a0d83c5d8588ab2c0038da1dffd0  4062  sig-cert-expired.pdf
78b22c62928fba797e8a2462169dddafd6105e9e07e19b80da61ac6bc28559f5  4062  sig-cert-fake-root.pdf
4f0db0275cd9cfa83342a6f561ef1d81ccabd6e27c434ec3612e7477220bbc4d  4062  sig-cert-keyusage.pdf
34ce583f328e642501dae4403bb0351fb37b32374d1efe239a4abf7ab9a1aa9c  4062  sig-cert-not-ca.pdf
28ac8741f88ab2276607efb254428849a52254ee724ea483c7fb9eb0ab02c112  4062  sig-cert-not-yet-valid.pdf
ac33b1fc5722f2620b9333ce2ab9f5ca64b0bb874598b51681cfada193ee136c  4062  sig-cert-self-signed.pdf
db6ede635a0193f07a6bd1e14951bb88c2409d33f34c8c0a607a1ec2a8fc7b7f  4062  sig-cert-spki-confusion.pdf
e0a0ca01de597f9e11d2e83fb4f2cdea67b316e57ce2eed76f2ccceae852d8b1  4062  sig-control-cades.pdf
2c1eeb9f9e46e3dbce9816279be181b22876bee31de8623b4e49a42f9c213852  4062  sig-control.pdf
e0b617c58742b3e8e8007c9243b6647b60dc94886405031d0cd9eef262b43b3c  4062  sig-ess-wrong-cert.pdf
e4f21138f0d346fcd4e90832c1d9c74d1580a6c49ee84f18a25c3046547e0f1a  4450  sig-isa-detached-xref.pdf
b6c2fea6d817a7b3ec1d948ad7b37cee8b7b0b00ebf3625ddc020b61755f7c29  4538  sig-isa-new-page.pdf
52d25f1a59937ae408647996f6ee4bba3ff212afd306314b7471013e0b193e1e  4169  sig-isa-no-xref.pdf
dda0afc45d8d57b75d0cd5112e6018f3a5504e27ecf9ff4202cb326c1c957d3e  4277  sig-isa-stale-startxref.pdf
a70854ec8830e7e22e31ca48608d85fa3479bac3ff24922f2aba62e366db557f  4062  sig-key-swap.pdf
5f410e3a48086321b6a002c91c6e18f0643635a681d3af50924d21cbeb3f6dbd  4062  sig-oid-ecdsa-on-rsa.pdf
f3e9b344c0a92f7f5597fe4cba649f319accb97d296a0981b372b674e42f6a93  4062  sig-oid-rsa-on-ecdsa.pdf
749f0002d9c07130f3203a656c23bc28b0d6fb38e10ad311a640f52abfce138b  409  sig-root.der
efb3c91c676be813e9a1291e25bfce7deac2fd324b8b999b38cafdc040e85bd7  4329  sig-shadow-hide-free.pdf
b61e0464487e94235a31d825b592b0a960cb146ee72f76da2788d502d2a72451  4452  sig-shadow-hide-replace.pdf
ed070ee981304bc3d8c2b188ba56f2f34cca514332e5a47a32c3d8d0afaa3550  4482  sig-shadow-hide.pdf
a57a0947726092b3193413d017c53e28deeb48f30b2c79dbc214a7805c0e90a9  4338  sig-shadow-replace.pdf
b63df73b35931ba7a0a1496ce6ec831119f743d5ad44a289c1812fa99d714305  4681  sig-shadow-root-swap.pdf
97b40fe8ddfa1cbcdfa83ab4bc4da65dc6bdd8f0a4849d09da8b70af219438b3  4171  sig-swa-hole-object.pdf
ade0d94d881ec4737a8c11787cfc44ccbde3baf287748421535ee28ebac2ac60  7284  sig-swa-sigdict-moved.pdf
10764f02a7139c13973927328906386c4df09658f5d5495f26474617e3dafa40  4448  sig-tamper-annot.pdf
9aabdbf95f24c5081c7d18b4551f5a72e1724343a07ab0ec038fee5fef243090  4277  sig-tamper-content.pdf
21f97270907568d7b75b4521145c2eb44451508716e7d2a0fa58cd25e28dc1fa  4288  sig-tamper-field.pdf
8e15e3c87e42bb3fe4e4062c73f87fc205da66d7339ba50afb19852c6ff6f550  4062  sig-tamper-inplace.pdf
ad2b00d56f8b8a2f7abd1f7b98bfc9ad9ad1622c577b77df6a165dac873e3c12  4503  sig-tamper-two-updates.pdf
d733aeeeb71ebd06a0a343a70d210df732209ab8dbf146691916e3ef8dec8288  4344  sig-tamper-xrefstream.pdf
b8f9a5c64146c020b34b203ce572dc7b1e20b02ea2819d7b338a369aabc67fa0  4062  sig-usf-byterange-empty.pdf
495abe7d0c6cb31641436281d2e6253dcb8408ec0381e641569266ed844f8300  4002  sig-usf-byterange-missing.pdf
1fb0c15be536ac5ab8731b75e0563c37d5b34248005d9f22a3d247258d9a4a29  4062  sig-usf-byterange-null.pdf
8c83a8340dab007221647fc60177f62eab13bd24d1d5b0865b8ec841afcb1015  4062  sig-usf-byterange-reals.pdf
702ea777c9e8e8f09bc01ed522dd687b60c16e0b73d2b9b6321db3ce0f67f784  4062  sig-usf-byterange-string.pdf
f898becadac1daf6654c5017133c92d2b39f9ae6f0163e9577d1427a2d75776b  1261  sig-usf-contents-empty.pdf
f79ed312712388716b05240a069b5ebc1024c80d9f78c1d6b392966cebe33c22  5686  sig-usf-contents-indirect.pdf
472d646fe72478e27ee585b1436253732751e1829efd6f5d8814d349d890f7b2  4062  sig-usf-contents-missing.pdf
b17c57b28f68992ba77a829954951de18cae5c7a5382a6246bdf748245554b0f  4062  sig-usf-contents-null.pdf
84c687a7782c3f3c7f5d2fd7952c338adccda6067b9e96291662bd5b44b85351  4062  sig-usf-contents-string.pdf
289ecf669d258544fc20547ff9c6e2922a2c59c49d3d858563a1cd6323d60076  4021  sig-usf-v-direct.pdf
70a82f1b796763ab8012693101aa73a776416107f1ac85f31db6732b1f7f85d1  5616  unclosed-brackets.pdf
badcbbe21bbbf974e4ede990919b0a609b7e46d14a2085c0ac40d9b336e8a465  235141  wide-dict.pdf
f4e9075eab6a69fc32c6d3f63fe9ebb214b1bbe69a17fd884f366e1c0b8ed571  235072  wide-inline-dict.pdf
db743975e7ee3e664f585427e4f204ea78ccc9c40527aa2a55c3511b3802cb1b  2463  xobject-fanout.pdf
9e7655834aec1df44870447e29b9ff88939703bd8bb121e42593f8d1609e4ced  931  xobject-mutual.pdf
ac430ca58cb2bfc7ea54a7e1e19cadb1cc3db855cd9d12314aa31da811a74e8b  730  xobject-recursive.pdf
c6f505f6e2493f84a8362a807bca0c4a69a5418c503b801820cd604aece08f59  852  xref-prev-cycle.pdf
73a838d997a4ab5b79a137e03b719b68b92c6ac659460f6f3f5e99ecec829cae  604  xref-prev-self.pdf
"""


def generate():
    for name, fn in FILES.items():
        data = fn()
        path = os.path.join(HERE, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(data)
        print("wrote %-28s %7d bytes" % (name, len(data)))
    lines = manifest_lines()
    if lines != MANIFEST.split("\n")[1:-1]:
        print("MANIFEST in generate.py is out of date; replace it with:")
        print("\n".join(lines))


def check_one(name, data):
    """Verify startxref and every in-use xref offset (following /Prev with a visited set)."""
    errs = []
    m = list(re.finditer(rb"startxref\n(\d+)\n%%EOF\n$", data))
    if not m:
        return ["no trailing startxref"]
    off = int(m[0].group(1))
    seen = set()
    sections = 0
    while off is not None and off not in seen:
        seen.add(off)
        sections += 1
        prev = None
        if data[off:off + 5] == b"xref\n":
            if not re.compile(rb"xref\n\d+ \d+\n").match(data, off):
                errs.append("bad xref header at %d" % off)
                break
            pos = off + 5
            # one or more subsections `start count` (the incremental updates of
            # many-revisions.pdf list only the objects they change)
            while True:
                mm = re.compile(rb"(\d+) (\d+)\n").match(data, pos)
                if not mm:
                    break
                start, size = int(mm.group(1)), int(mm.group(2))
                pos = mm.end()
                for i in range(start, start + size):
                    line = data[pos:pos + 20]
                    pos += 20
                    if len(line) != 20 or line[-2:] != b" \n":
                        errs.append("entry %d malformed" % i)
                        continue
                    o, g, t = int(line[:10]), int(line[11:16]), line[17:18]
                    if t == b"n" and not data[o:].startswith(b"%d %d obj\n" % (i, g)):
                        errs.append("entry %d offset %d does not point at '%d %d obj'"
                                    % (i, o, i, g))
            tm = re.compile(rb"trailer\n<<(.*?)>>\n", re.S).match(data, pos)
            if not tm:
                errs.append("no trailer after xref at %d" % off)
                break
            pm = re.search(rb"/Prev (\d+)", tm.group(1))
            prev = int(pm.group(1)) if pm else None
        else:
            hm = re.compile(rb"(\d+) 0 obj\n<< (.*?) >>\nstream\n", re.S).match(data, off)
            if not hm or b"/Type /XRef" not in hm.group(2):
                errs.append("startxref/Prev %d points at neither 'xref' nor an xref stream" % off)
                break
            d = hm.group(2)
            size = int(re.search(rb"/Size (\d+)", d).group(1))
            w = [int(x) for x in re.search(rb"/W \[(\d+) (\d+) (\d+)\]", d).groups()]
            ln = int(re.search(rb"/Length (\d+)", d).group(1))
            body = data[hm.end():hm.end() + ln]
            if data[hm.end() + ln:hm.end() + ln + 10] != b"\nendstream":
                errs.append("xref stream /Length wrong")
            if b"/Filter /FlateDecode" in d:
                body = zlib.decompress(body)
            rl = sum(w)
            if rl * size != len(body):
                errs.append("xref stream length %d != %d entries * %d" % (len(body), size, rl))
            rows = [struct.unpack(">BIH", body[i * rl:(i + 1) * rl]) for i in range(size)]
            members = {}
            for i, (t, a, b) in enumerate(rows):
                if t == 1 and not data[a:].startswith(b"%d %d obj\n" % (i, b)):
                    errs.append("entry %d offset %d does not point at '%d %d obj'" % (i, a, i, b))
                if t == 2 and name in LONG_FILES:
                    if a not in members:
                        members[a] = objstm_members(data, rows, a)
                    if members[a] is None or b >= len(members[a]) or members[a][b] != i:
                        errs.append("type-2 entry %d is not member %d of object stream %d"
                                    % (i, b, a))
                elif t == 2 and name != "objstm-self-container.pdf" and name != "length-mutual.pdf":
                    errs.append("unexpected type-2 entry %d" % i)
            pm = re.search(rb"/Prev (\d+)", d)
            prev = int(pm.group(1)) if pm else None
        off = prev
    if off is not None and off in seen:
        # Expected for the cyclic files; stopped by the visited set.
        pass
    return errs


def objstm_members(data, rows, n):
    """Object numbers listed in the header of object stream `n` (a type-1 entry of `rows`), or
    None when it is not a well-formed (optionally Flate) object stream."""
    if n >= len(rows) or rows[n][0] != 1:
        return None
    hm = re.compile(rb"%d 0 obj\n<< (.*?) >>\nstream\n" % n, re.S).match(data, rows[n][1])
    if not hm or b"/Type /ObjStm" not in hm.group(1):
        return None
    d = hm.group(1)
    cnt = int(re.search(rb"/N (\d+)", d).group(1))
    first = int(re.search(rb"/First (\d+)", d).group(1))
    ln = int(re.search(rb"/Length (\d+)", d).group(1))
    body = data[hm.end():hm.end() + ln]
    if b"/Filter /FlateDecode" in d:
        body = zlib.decompress(body)
    elif b"/Filter [/FlateDecode /FlateDecode]" in d:
        # only the header is needed: inflate the inner layer up to `first` bytes
        body = zlib.decompressobj().decompress(zlib.decompress(body), first)
    nums = [int(x) for x in body[:first].split()]
    if len(nums) != 2 * cnt:
        return None
    return nums[0::2]


def manifest_lines():
    """The MANIFEST table for the current generator output."""
    return ["%s  %d  %s" % (hashlib.sha256(d).hexdigest(), len(d), n)
            for n, d in sorted((n, fn()) for n, fn in FILES.items())]


def sig_check(name, data):
    """The signature files: the generator already verified every signature it made (in
    Python); with OpenSSL installed, the CMS of the `SIG_OPENSSL` files is verified again by
    `openssl cms -verify -noverify` over the ByteRange's bytes. Without OpenSSL nothing more
    is checked (the byte comparison and MANIFEST still are)."""
    if name not in SIG_OPENSSL or shutil.which("openssl") is None:
        return []
    m = re.search(rb"/ByteRange \[0 (\d+) (\d+) (\d+)\]", data)
    a, b, c = (int(x) for x in m.groups())
    der = bytes.fromhex(data[a + 1:b - 1].decode())
    with tempfile.TemporaryDirectory() as tmp:
        sig, cov = os.path.join(tmp, "s.der"), os.path.join(tmp, "c.bin")
        with open(sig, "wb") as f:
            f.write(der.rstrip(b"\x00"))
        with open(cov, "wb") as f:
            f.write(data[:a] + data[b:b + c])
        r = subprocess.run(["openssl", "cms", "-verify", "-noverify", "-binary", "-inform", "DER",
                            "-in", sig, "-content", cov, "-out", os.devnull],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return [] if r.returncode == 0 else ["openssl cms -verify fails: " +
                                         r.stderr.decode(errors="replace").strip()[:200]]


def check():
    bad = 0
    for name in FILES:
        path = os.path.join(HERE, name)
        with open(path, "rb") as f:
            data = f.read()
        if data != FILES[name]():
            print("FAIL %s: file differs from generator output" % name)
            bad += 1
            continue
        if name in SIG_FILES:
            errs = sig_check(name, data)
        elif name in REPAIR_ONLY:
            errs = [] if (b"startxref" not in data and b"xref\n" not in data
                          and b"trailer" not in data) else ["has cross-reference data"]
        else:
            errs = check_one(name, data)
        if errs:
            bad += 1
            print("FAIL %s: %s" % (name, "; ".join(errs)))
        else:
            print("ok   %s" % name)
    recorded = MANIFEST.split("\n")[1:-1]
    for line in manifest_lines():
        if line not in recorded:
            bad += 1
            print("FAIL MANIFEST: no line %s" % line)
    names = set(line.split("  ")[2] for line in recorded)
    for name in sorted(names - set(FILES)):
        bad += 1
        print("FAIL MANIFEST: %s is not generated" % name)
    on_disk = set(n for n in os.listdir(HERE) if n.endswith(".pdf"))
    for name in sorted(on_disk - set(FILES)):
        bad += 1
        print("FAIL unexpected file %s (not generated)" % name)
    return 1 if bad else 0


if __name__ == "__main__":
    if "--check" in sys.argv[1:]:
        sys.exit(check())
    generate()
