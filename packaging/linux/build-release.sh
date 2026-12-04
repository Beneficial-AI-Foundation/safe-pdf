#!/bin/sh
# Builds, self-checks and packs the Linux release archive of SafePDF (docs/release.md).
#
#   packaging/linux/build-release.sh LEAN_PREFIX JPEG2000_SRC TCLTK_PREFIX TCL_SRC TK_SRC OUT_ARCHIVE
#
# LEAN_PREFIX   the Lean toolchain (bin/lake, bin/lean), e.g. /opt/lean on VeriLib
# JPEG2000_SRC  the unpacked source of the one Lake dependency, `jpeg2000` (jpeg2000-lean at
#               the revision pinned in lake-manifest.json); Lake uses it instead of cloning
# TCLTK_PREFIX  the Tcl/Tk 9 install prefix (lib/pkgconfig/tk.pc, lib/libtcl9tk9.0.so, …)
# TCL_SRC       the unpacked Tcl source tree (for its license.terms)
# TK_SRC        the unpacked Tk source tree (for its license.terms)
# OUT_ARCHIVE   the .tar.gz to write
#
# Run from the repository root. Needs no network: the Lake dependency comes from JPEG2000_SRC
# through `.lake/package-overrides.json`, which Lake reads on top of the manifest.
# The archive is packed deterministically from SOURCE_DATE_EPOCH (sorted names, fixed owner,
# mtime and modes, gzip -n), so two builds of one commit give the same bytes.
set -eu

[ $# -eq 6 ] || { echo "usage: $0 LEAN_PREFIX JPEG2000_SRC TCLTK_PREFIX TCL_SRC TK_SRC OUT_ARCHIVE" >&2; exit 2; }
lean=$1 jpx=$2 tcltk=$3 tclsrc=$4 tksrc=$5 out=$6
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"

export PATH="$lean/bin:$PATH"
# Set before the first `lake` call: the lakefile computes the viewer's Tk link flags with
# pkg-config when it is elaborated, and Lake caches that elaboration.
export PKG_CONFIG_PATH="$tcltk/lib/pkgconfig"
pkg-config --exists tk || { echo "Tk not found under $tcltk/lib/pkgconfig" >&2; exit 1; }

# 0. The Lake dependency from the pinned source, not the network: a path entry in
#    `.lake/package-overrides.json` replaces the manifest's git entry for `jpeg2000`. Were it
#    ignored, Lake would try to clone, which fails loudly in the offline builder.
[ -f "$jpx/lakefile.lean" ] || { echo "no jpeg2000 package at $jpx" >&2; exit 1; }
jpx=$(cd "$jpx" && pwd)
mkdir -p .lake
printf '{"version": "1.3.0",\n "packages": [{"type": "path", "name": "jpeg2000", "dir": "%s", "inherited": false, "scope": "", "configFile": "lakefile.lean", "manifestFile": "lake-manifest.json"}]}\n' "$jpx" > .lake/package-overrides.json

# 1. Build: the default targets (library, inspect, worker, worker-probe), the viewer, the tests.
lake build
lake build viewer tests

# 2. Self-checks: every test suite, then proof hygiene (no sorry/partial/unsafe in the
#    verified directories; every audited theorem depends only on the three standard axioms).
# The adversarial suite's wall-clock bounds (2 s per call, 5 s per file) are for a developer machine;
# on a shared build machine a call took 2010 ms once, so the release build allows three times as long.
SAFEPDF_TIME_SCALE=3 lake exe tests
scripts/check-hygiene.sh

# 3. Stage. The viewer looks for `worker` next to its own executable.
dist=dist/SafePDF
rm -rf dist
mkdir -p "$dist/bin" "$dist/lib"
cp .lake/build/bin/viewer .lake/build/bin/worker .lake/build/bin/inspect "$dist/bin/"
for f in "$tcltk"/lib/lib*.so*; do
  [ -e "$f" ] && cp -P "$f" "$dist/lib/"
done
cp -R "$tcltk/lib/tcl9.0" "$tcltk/lib/tk9.0" "$dist/lib/"
if [ -d "$tcltk/lib/tcl9" ]; then cp -R "$tcltk/lib/tcl9" "$dist/lib/"; fi
cp packaging/linux/safe-pdf "$dist/safe-pdf"
cp packaging/linux/README.txt "$dist/README.txt"
cp LICENSE "$dist/LICENSE"
cp "$tclsrc/license.terms" "$dist/LICENSE-tcl.txt"
cp "$tksrc/license.terms" "$dist/LICENSE-tk.txt"
chmod 0755 "$dist/safe-pdf" "$dist/bin/viewer" "$dist/bin/worker" "$dist/bin/inspect"

# 4. Pack deterministically.
(cd dist && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - SafePDF) | gzip -n -9 > "$out"
echo "wrote $out"
