#!/usr/bin/env bash
# Planted-violation fixtures for the capability scan (task 17.3b; Plan.md section 6 "Phase 17").
# Run from the repo root:  scripts/capscan-fixtures/run.sh [-q]
#   -q  print each scan's output only when its verdict is unexpected (used by check-hygiene.sh)
#
# Compiles the fixture modules under scripts/capscan-fixtures/CapscanFixture/ (they import only
# Init/Std, a few seconds) into a temporary directory with `lean -o`, then runs the real scan
# (scripts/envscan.lean --caps: environment import, graph extraction, check) on them as executables of a
# fixture project whose interpreter is CapscanFixture.Run, and checks each verdict:
#   clean     main reaches files/clock only through Run; refs and tasks  -> pass
#   bad-fs    IO.FS.readFile in a partial def outside Run                 -> fail
#   bad-net   Std.Async.TCP socket + an own @[extern] outside Run          -> fail
#   bad-init  IO.getEnv in an `initialize` not reachable from main         -> fail
#   bad-fs with its module allowlisted                                     -> pass
#   clean with a stale allowlist entry                                     -> fail
# Exit 0 when every case gives the expected verdict.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
cd "$repo"
quiet=0
if [ "${1:-}" = "-q" ]; then quiet=1; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

lp="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp:$lp"
mkdir -p "$tmp/CapscanFixture"
for m in Run Clean BadFs BadNet BadInit; do
  lean -R "$here" -o "$tmp/CapscanFixture/$m.olean" "$here/CapscanFixture/$m.lean"
done

common=(--project CapscanFixture --run CapscanFixture.Run --olean-dir "$tmp")
status=0
# expect NAME EXPECTED-EXIT ARGS...
expect() {
  local name="$1" want="$2"; shift 2
  local got=0
  out="$(lean --run scripts/envscan.lean --caps "${common[@]}" "$@" 2>&1)" || got=$?
  if [ "$quiet" = 0 ] || [ "$got" != "$want" ]; then printf '%s\n' "$out" | sed 's/^/    /'; fi
  if [ "$got" = "$want" ]; then
    echo "[ok] $name: exit $got as expected"
  else
    echo "[FAIL] $name: exit $got, expected $want"
    status=1
  fi
}

expect "clean fixture passes"             0 --exe clean=CapscanFixture.Clean
expect "planted IO.FS.readFile fails"     1 --exe bad-fs=CapscanFixture.BadFs
expect "planted TCP + @[extern] fails"    1 --exe bad-net=CapscanFixture.BadNet
expect "planted initialize getEnv fails"  1 --exe bad-init=CapscanFixture.BadInit
expect "allowlisted planted module passes" 0 --exe bad-fs=CapscanFixture.BadFs \
  --allow CapscanFixture.BadFs
expect "stale allowlist entry fails"      1 --exe clean=CapscanFixture.Clean \
  --allow CapscanFixture.BadFs
if [ "$status" = 0 ]; then echo "capscan fixtures: all as expected"; else echo "capscan fixtures: FAILED"; fi
exit $status
