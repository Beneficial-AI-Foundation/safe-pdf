#!/usr/bin/env python3
"""Generate the adversarial seed PDFs (Bogk & Schoepl style malicious structure) and the
long-structure files of task 13.5.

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
import struct
import sys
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
        if name in REPAIR_ONLY:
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
