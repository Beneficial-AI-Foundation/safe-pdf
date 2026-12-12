#!/usr/bin/env bash
# Proof-hygiene guard (Plan.md section 3 rule 3, tasks 0.3, 13.9, 13.16 and 17.3b). Run from the repo root.
#   scripts/check-hygiene.sh [--root DIR] [--lib DIR] [--no-axioms] [--no-envscan] [--no-source] [--no-reach] [--no-capscan]
# --root DIR     scan DIR's sources (and the strict modules found there) instead of the current
#                directory (for testing the guard itself, scripts/test-hygiene.sh)
# --lib DIR      extra directory with built .oleans of the modules under --root (the self-test)
# --no-axioms    skip the `#print axioms` check (it needs built .oleans)
# --no-envscan   skip the environment scan (scripts/envscan.lean; it needs built .oleans)
# --no-source    skip the source scan
# --no-reach     skip the reach guard (scripts/envscan.lean --reach; it needs built .oleans)
# --no-capscan   skip the capability scan (task 17.3b, scripts/envscan.lean --caps): it builds the
#                .oleans of the shipped executables' root modules (SafePdfViewer, SafePdfWorker,
#                SafePdfInspect; no Tk needed, only linking `viewer` needs Tk), runs the scan's
#                synthetic self-test, the scan, and the planted fixtures
#                (scripts/capscan-fixtures/run.sh). It always runs on the repository, not --root.
# Steps: source scan (hygiene.py), `#print axioms` (axioms.lean), environment scan (envscan.lean),
# reach guard (envscan.lean --reach, task 13.16: no GUI root reaches the parser, interpreter,
# renderer or writer), capability scan (envscan.lean --caps, task 17.3b: the shipped executables
# reach IO only through the interpreter SafePdf.Shell.Run). One script, scripts/envscan.lean,
# holds all three scans (capscan.lean was folded into it in the Phase 17 merge, 2026-12-11). On
# the real tree the reach guard first builds the .oleans of its roots (`lake build +SafePdfViewer
# SafePdfFfi`: Lean modules only, no Tk, no C; a no-op when built); with --root it takes every
# module under DIR/SafePdf/Shell as a root module (the self-test).
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(dirname "$here")"
root="."
lib=""
axioms=1
envscan=1
source=1
reach=1
capscan=1
while [ $# -gt 0 ]; do
  case "$1" in
    --root) root="${2:?--root needs a directory}"; shift 2 ;;
    --lib) lib="${2:?--lib needs a directory}"; shift 2 ;;
    --no-axioms) axioms=0; shift ;;
    --no-envscan) envscan=0; shift ;;
    --no-source) source=0; shift ;;
    --no-reach) reach=0; shift ;;
    --no-capscan) capscan=0; shift ;;
    *) echo "usage: $0 [--root DIR] [--lib DIR] [--no-axioms] [--no-envscan] [--no-source] [--no-reach] [--no-capscan]" >&2; exit 2 ;;
  esac
done

status=0
if [ "$source" = 1 ]; then
  python3 -I "$here/hygiene.py" scan --root "$root" || status=1
fi

if [ "$axioms" = 1 ]; then
  (
    cd "$repo"
    if out="$(lake env lean scripts/axioms.lean 2>&1)"; then
      printf '%s\n' "$out" | python3 -I "$here/hygiene.py" axioms
    else
      printf '%s\n' "$out" >&2
      echo "axioms: scripts/axioms.lean failed to elaborate" >&2
      exit 1
    fi
  ) || status=1
fi

if [ "$envscan" = 1 ]; then
  # --root is made absolute before the cd into the repo (lake env needs the repo's lakefile)
  absroot="$(cd "$root" && pwd)"
  mods="$(python3 -I "$here/hygiene.py" modules --root "$absroot")"
  if [ -z "$mods" ]; then
    echo "envscan: no strict modules under $root" >&2
    status=1
  else
    (
      cd "$repo"
      if [ -n "$lib" ]; then export ENVSCAN_LIB="$(cd "$lib" && pwd)"; fi
      # shellcheck disable=SC2086  # one argument per module name
      lake env lean --run scripts/envscan.lean $mods
    ) || status=1
  fi
fi

if [ "$reach" = 1 ]; then
  absroot="$(cd "$root" && pwd)"
  (
    cd "$repo"
    if [ "$root" = "." ]; then
      # The roots' .oleans (the Tk viewer's root module and the C API's modules).
      if ! out="$(lake build +SafePdfViewer SafePdfFfi 2>&1)"; then
        printf '%s\n' "$out" | tail -20 >&2
        echo "reach: cannot build the GUI roots' .oleans" >&2
        exit 1
      fi
      lake env lean --run scripts/envscan.lean --reach
    else
      if [ -n "$lib" ]; then
        # Lean looks a module up in the first search-path entry that has its root directory
        # (`SafePdf/`), so the fixture's .oleans go into an overlay of the real build (symbolic
        # links; --remove-destination never writes through one) that is searched first.
        overlay="$(mktemp -d)"
        trap 'rm -rf "$overlay"' EXIT
        cp -rs "$repo/.lake/build/lib/lean/SafePdf" "$overlay/SafePdf"
        if [ -d "$lib/SafePdf" ]; then cp -r --remove-destination "$lib/SafePdf/." "$overlay/SafePdf/"; fi
        export ENVSCAN_LIB="$overlay"
      fi
      gui=""
      if [ -d "$absroot/SafePdf/Shell" ]; then
        gui="$(cd "$absroot" && find SafePdf/Shell -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g' | paste -sd, -)"
      fi
      if [ -z "$gui" ]; then
        echo "reach: no GUI modules under $root (skipped)"
      else
        lake env lean --run scripts/envscan.lean --reach --modules "$gui"
      fi
    fi
  ) || status=1
fi

# The capability scan runs on the repository only (not on a --root fixture of the self-test).
if [ "$capscan" = 1 ] && [ "$root" = "." ]; then
  cd "$repo"
  # `lake build` does not build the viewer's modules (the `viewer` exe is not a default target),
  # and a stale .olean would be scanned silently, so build the three roots' .oleans here.
  if ! out="$(lake build +SafePdfViewer +SafePdfWorker +SafePdfInspect 2>&1)"; then
    printf '%s\n' "$out" >&2
    echo "capscan: building the executables' root modules failed" >&2
    status=1
  else
    lake env lean --run scripts/envscan.lean --caps --selftest || status=1
    lake env lean --run scripts/envscan.lean --caps || status=1
    scripts/capscan-fixtures/run.sh -q || status=1
  fi
fi
exit $status
