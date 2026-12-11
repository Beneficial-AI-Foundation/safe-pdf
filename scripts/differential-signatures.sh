#!/usr/bin/env bash
# Signature differential (task 14.12; Plan.md §6 Phase 14, M14 (1); docs/corpus.md "Signed PDFs").
# Run from anywhere; works in the repo root.
#
#   scripts/differential-signatures.sh [--build] [--corpus DIR] [--no-corpus]
#
# Compares our signature verdicts (inspector view `signatures`) per signature with pdfsig
# (poppler), OpenSSL (`openssl cms -verify` on the /Contents at the ByteRange gap, the covered
# bytes as content) and NSS (`vfychain -pp`, trust only), with the same anchors and time for
# every tool (scripts/corpus/signed.py has the agreement rules and the documented differences):
#
#   1. golden verdicts: Tests/golden/sig/*.pdf against *.pdf.expected (text view, anchor
#      root.der, SAFEPDF_NOW=1796472000 = 2026-12-05 12:00:00Z), and the matrix's own OpenSSL
#      re-check (Tests/golden/sig/generate.py --check);
#   2. the signed-fixture matrix (Tests/golden/sig) with its root as anchor;
#   3. 14.8's fixtures (Tests/fixtures-sig-verify) with their root, with the unrelated root
#      (every chain untrusted in every tool), and at 2037-01-01 (after every certificate expired);
#   4. 14.7's structural fixtures (Tests/fixtures-sig: dummy /Contents, ByteRange tricks) with no
#      anchors: integrity only;
#   5. the corpus (default corpus/files, if present): survey of signature fields, then compare
#      every file with a signed form field.
#
# Every external tool is optional (a missing one is a skip); without a built inspector the
# script exits 0 with a message (use --build to build it first).
# Exit status: 1 if any step finds an unexplained disagreement or a golden mismatch, else 0.
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(dirname "$here")"
cd "$repo"

build=0
corpus="corpus/files"
while [ $# -gt 0 ]; do
  case "$1" in
    --build) build=1 ;;
    --corpus) corpus="${2:?--corpus needs a directory}"; shift ;;
    --no-corpus) corpus="" ;;
    -h|--help) sed -n '2,26p' "$0"; exit 0 ;;
    *) echo "differential-signatures.sh: unknown argument '$1'" >&2; exit 2 ;;
  esac
  shift
done

if [ "$build" = 1 ]; then
  lake build inspect || exit 1
fi
if [ ! -x .lake/build/bin/inspect ]; then
  echo "differential-signatures.sh: inspector not built (.lake/build/bin/inspect); skipped"
  exit 0
fi

py() { python3 -I "$@"; }
status=0
step() {
  echo
  echo "== $1"
  shift
  "$@" || status=1
}

now=1796472000      # 2026-12-05 12:00:00Z, inside every fixture certificate's validity
later=2114380800    # 2037-01-01 00:00:00Z, after every fixture certificate expired

step "golden verdicts (Tests/golden/sig)" py scripts/corpus/signed.py golden Tests/golden/sig
step "matrix OpenSSL re-check" py Tests/golden/sig/generate.py --check
step "matrix vs pdfsig/OpenSSL/NSS (anchor: matrix root)" \
  py scripts/corpus/signed.py compare --quiet --anchors Tests/golden/sig/root.der --now "$now" \
  Tests/golden/sig/*.pdf
step "14.8 fixtures (anchor: their root)" \
  py scripts/corpus/signed.py compare --quiet --anchors Tests/fixtures-sig-verify/root.der \
  --now "$now" Tests/fixtures-sig-verify/*.pdf
step "14.8 fixtures (anchor: an unrelated root)" \
  py scripts/corpus/signed.py compare --quiet --anchors Tests/fixtures-sig-verify/other-root.der \
  --now "$now" Tests/fixtures-sig-verify/*.pdf
step "14.8 fixtures at 2037-01-01 (every certificate expired)" \
  py scripts/corpus/signed.py compare --quiet --anchors Tests/fixtures-sig-verify/root.der \
  --now "$later" Tests/fixtures-sig-verify/*.pdf
step "14.7 structural fixtures (no anchors)" \
  py scripts/corpus/signed.py compare --quiet --now "$now" Tests/fixtures-sig/*.pdf
if [ -n "$corpus" ] && [ -d "$corpus" ]; then
  step "corpus ($corpus)" py scripts/corpus/signed.py corpus --corpus "$corpus" --quiet
else
  echo
  echo "== corpus: ${corpus:-disabled} not present, skipped"
fi

echo
if [ "$status" = 0 ]; then
  echo "differential-signatures: OK"
else
  echo "differential-signatures: FAILED (see DISAGREE / MISMATCH lines above)"
fi
exit "$status"
