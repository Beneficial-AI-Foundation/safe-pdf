#!/usr/bin/env python3
"""Signature-coverage fixtures (task 14.7, Tests/SigCoverage.lean).

Signed-looking PDFs: an AcroForm field with /FT /Sig whose /V is a signature dictionary with
a /ByteRange and a dummy /Contents (no real cryptography: the coverage check is structural).
The ByteRange is written with a fixed width, so its value can be patched after the layout is
known without moving any byte.

  signed.pdf         one revision; ByteRange covers the whole file minus the /Contents
                     token: covers revisions 0..0 of 1, no changes.
  appended.pdf       signed.pdf plus an incremental update: the text annotation 6 changes,
                     the page 3 gets a new /Annots, object 8 (a new annotation) is added and
                     object 7 (the /Info dictionary) is freed. Covers 1 of 2 sections; the
                     changes are 3 changed, 6 changed, 7 freed, 8 added.
  appended-full.pdf  as appended.pdf, but the signature's ByteRange covers the whole updated
                     file (b + c = file length): covers 2 of 2, no changes.
  appended-mid.pdf   as appended.pdf, but the ByteRange ends inside the update: rejected
                     (the covered prefix does not end at a revision's %%EOF).
  sig-in-update.pdf  revision 0 unsigned; revision 1 adds the signature field and dictionary
                     (signing covers revisions 0 and 1); revision 2 changes annotation 6:
                     covers 2 of 3, changes 6 changed.
  kids.pdf           the signature field is a non-terminal node (/FT /Sig and /V on the
                     parent, the widget is its kid): harvesting follows /Kids and inheritance.
  gap-shift.pdf      ByteRange [0 a+1 b c]: the gap is not exactly the /Contents token.
  gap-decoy.pdf      the signature dictionary has a /Decoy hex string after /Contents and
                     the gap is the decoy: rejected (the gap must be the /Contents value).
  overlap.pdf        the second range starts before the end of the first (b < a).
  past-eof.pdf       b + c is past the end of the file.
  mid-revision.pdf   b + c ends before the %%EOF of the only revision.
  negative.pdf       a negative ByteRange entry.
  extra-range.pdf    six numbers in the ByteRange (three ranges).
  start-nonzero.pdf  the first range does not start at 0.

Stdlib only, deterministic. Usage:
    python3 -I Tests/fixtures-sig/generate.py           # write the PDFs
    python3 -I Tests/fixtures-sig/generate.py --check   # verify the files on disk
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HEADER = b"%PDF-1.7\n%\xe2\xe3\xcf\xd3\n"

BR_WIDTH = 64
BR_MARK = b"[" + b"#" * (BR_WIDTH - 2) + b"]"
CONTENTS = b"<" + b"3082" + b"00" * 62 + b">"
DECOY = b"<" + b"00" * 64 + b">"


def obj(num, body):
    return b"%d 0 obj\n%s\nendobj\n" % (num, body)


def section(base, objs, trailer, prev=None, free=()):
    """Append objects and one classic xref section to `base`.

    objs: list of (num, bytes of the whole object); free: object numbers freed by this
    section (each gets a free entry with generation 1; entry 0 heads the free list)."""
    out = bytearray(base)
    ents = {}
    for num, b in objs:
        ents[num] = b"%010d %05d n\r\n" % (len(out), 0)
        out += b
    free = sorted(free)
    if prev is None or free:
        head = free[0] if free else 0
        ents[0] = b"%010d 65535 f\r\n" % head
    for i, n in enumerate(free):
        nxt = free[i + 1] if i + 1 < len(free) else 0
        ents[n] = b"%010d 00001 f\r\n" % nxt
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
            out += ents[n]
    tr = trailer
    if prev is not None:
        tr += b" /Prev %d" % prev
    out += b"trailer\n<< " + tr + b" >>\nstartxref\n%d\n%%%%EOF\n" % xref
    return bytes(out)


def startxref(data):
    return int(data.rsplit(b"startxref\n", 1)[1].split(b"\n")[0])


def sig_dict(extra=b""):
    return (b"<< /Type /Sig /Filter /Adobe.PPKLite /SubFilter /adbe.pkcs7.detached "
            b"/ByteRange " + BR_MARK + b" /Contents " + CONTENTS + extra +
            b" /M (D:20261205000000Z) >>")


CATALOG = obj(1, b"<< /Type /Catalog /Pages 2 0 R /AcroForm << /Fields [ 4 0 R ] "
                 b"/SigFlags 3 >> >>")
CATALOG_UNSIGNED = obj(1, b"<< /Type /Catalog /Pages 2 0 R >>")
PAGES = obj(2, b"<< /Type /Pages /Kids [ 3 0 R ] /Count 1 >>")


def page(annots):
    return obj(3, b"<< /Type /Page /Parent 2 0 R /MediaBox [ 0 0 200 200 ] /Annots [ %s ] >>"
               % annots)


WIDGET = obj(4, b"<< /Type /Annot /Subtype /Widget /FT /Sig /T (Sig1) /V 5 0 R "
                b"/Rect [ 0 0 0 0 ] /F 132 /P 3 0 R >>")
NOTE = obj(6, b"<< /Type /Annot /Subtype /Text /Rect [ 10 10 30 30 ] /Contents (original) >>")
NOTE2 = obj(6, b"<< /Type /Annot /Subtype /Text /Rect [ 10 10 30 30 ] /Contents (CHANGED) >>")
INFO = obj(7, b"<< /Producer (safe-pdf signature fixture) >>")
NEW = obj(8, b"<< /Type /Annot /Subtype /Text /Rect [ 40 40 60 60 ] /Contents (added) >>")


def rev0_signed(sig_extra=b"", widget=WIDGET, more=()):
    objs = [(1, CATALOG), (2, PAGES), (3, page(b"4 0 R 6 0 R")), (4, widget),
            (5, obj(5, sig_dict(sig_extra))), (6, NOTE), (7, INFO)] + list(more)
    size = max(n for n, _ in objs) + 1
    return section(HEADER, objs, b"/Size %d /Root 1 0 R /Info 7 0 R" % size)


def update(base):
    """The tampering update: annotation 6 changed, page 3 rewritten, 8 added, 7 freed."""
    objs = [(3, page(b"4 0 R 6 0 R 8 0 R")), (6, NOTE2), (8, NEW)]
    return section(base, objs, b"/Size 9 /Root 1 0 R", prev=startxref(base), free=[7])


def patch(data, values):
    """Write the ByteRange `values` into the fixed-width placeholder."""
    i = data.index(BR_MARK)
    txt = b"[" + b" ".join(b"%d" % v for v in values)
    if len(txt) + 1 > BR_WIDTH:
        raise ValueError("ByteRange too wide")
    txt = txt.ljust(BR_WIDTH - 1) + b"]"
    return data[:i] + txt + data[i + BR_WIDTH:]


def gap(data, token=CONTENTS):
    """(a, b) of the hex-string `token` inside the signature dictionary."""
    i = data.index(BR_MARK)
    a = data.index(token, i)
    return a, a + len(token)


def ranges(data, end=None):
    a, b = gap(data)
    end = len(data) if end is None else end
    return a, b, end - b


def signed():
    d = rev0_signed()
    a, b, c = ranges(d)
    return patch(d, [0, a, b, c])


def appended():
    return update(signed())


def appended_full():
    d = update(rev0_signed())
    a, b, c = ranges(d)
    return patch(d, [0, a, b, c])


def appended_mid():
    d = update(rev0_signed())
    a, b, _ = ranges(d)
    end = len(rev0_signed()) + 30
    return patch(d, [0, a, b, end - b])


def sig_in_update():
    objs = [(1, CATALOG_UNSIGNED), (2, PAGES), (3, page(b"6 0 R")), (6, NOTE), (7, INFO)]
    r0 = section(HEADER, objs, b"/Size 8 /Root 1 0 R /Info 7 0 R")
    objs1 = [(1, CATALOG), (3, page(b"4 0 R 6 0 R")), (4, WIDGET), (5, obj(5, sig_dict()))]
    r1 = section(r0, objs1, b"/Size 8 /Root 1 0 R /Info 7 0 R", prev=startxref(r0))
    a, b, c = ranges(r1)
    r1 = patch(r1, [0, a, b, c])
    objs2 = [(6, NOTE2)]
    return section(r1, objs2, b"/Size 8 /Root 1 0 R /Info 7 0 R", prev=startxref(r1))


def kids():
    parent = obj(4, b"<< /FT /Sig /T (Sig1) /V 5 0 R /Kids [ 9 0 R ] >>")
    kid = obj(9, b"<< /Type /Annot /Subtype /Widget /Parent 4 0 R /Rect [ 0 0 0 0 ] "
                 b"/F 132 /P 3 0 R >>")
    d = rev0_signed(widget=parent, more=[(9, kid)])
    a, b, c = ranges(d)
    return patch(d, [0, a, b, c])


def variant(fn):
    def build():
        d = rev0_signed()
        a, b, c = ranges(d)
        return patch(d, fn(a, b, c))
    return build


def gap_decoy():
    d = rev0_signed(sig_extra=b" /Decoy " + DECOY)
    a, b = gap(d, DECOY)
    return patch(d, [0, a, b, len(d) - b])


FILES = {
    "signed.pdf": signed,
    "appended.pdf": appended,
    "appended-full.pdf": appended_full,
    "appended-mid.pdf": appended_mid,
    "sig-in-update.pdf": sig_in_update,
    "kids.pdf": kids,
    "gap-shift.pdf": variant(lambda a, b, c: [0, a + 1, b, c]),
    "gap-decoy.pdf": gap_decoy,
    "overlap.pdf": variant(lambda a, b, c: [0, a, a - 10, c + b - a + 10]),
    "past-eof.pdf": variant(lambda a, b, c: [0, a, b, c + 5]),
    "mid-revision.pdf": variant(lambda a, b, c: [0, a, b, c - 20]),
    "negative.pdf": variant(lambda a, b, c: [0, -a, b, c]),
    "extra-range.pdf": variant(lambda a, b, c: [0, a, b, c - 10, b + c - 5, 5]),
    "start-nonzero.pdf": variant(lambda a, b, c: [1, a, b, c]),
}


def main():
    check = "--check" in sys.argv[1:]
    bad = 0
    for name, fn in FILES.items():
        data = fn()
        path = os.path.join(HERE, name)
        if check:
            try:
                with open(path, "rb") as f:
                    same = f.read() == data
            except OSError:
                same = False
            if not same:
                print(f"MISMATCH {name}")
                bad += 1
        else:
            with open(path, "wb") as f:
                f.write(data)
            print(f"wrote {name} ({len(data)} bytes)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
