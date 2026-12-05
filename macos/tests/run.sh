#!/usr/bin/env bash
# Builds and runs the C API v2 test (task 11.3a1): macos/tests/core_test.c over the real
# confined worker, on the goldens under Tests/golden/. Headless (no window, no AppKit).
#   macos/tests/run.sh
#   SAFEPDF_SANITIZE=1 macos/tests/run.sh   (task 13.11: ASan + UBSan, macos/tests/cflags.sh)
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
macos="$(dirname "$here")"
repo="$(dirname "$macos")"
# shellcheck source=cflags.sh
. "$here/cflags.sh"

if [ "$(uname)" != Darwin ]; then
  echo "macos/tests/run.sh: macOS only" >&2
  exit 1
fi

"$macos/build.sh"
# `lake build macosFfi` does not build the worker executable: build it explicitly.
(cd "$repo" && lake build worker)
bin="$macos/build/core_test"
[ -z "$san_tag" ] || bin="$macos/build/sanitize/core_test"
"$bin" "$repo/.lake/build/bin/worker" "$repo/Tests/golden"
