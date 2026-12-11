#!/usr/bin/env python3
"""Run a command whose assertion fails, with `C` bytes waiting on its stdin (task 13.62).

Test-only helper of scripts/assert-abort-test.sh and scripts/asserts.sh (docs/sanitizers.md
section 6). The command's stdin is a pipe holding N bytes `C` (the answer "(C)ontinue" of the
Lean runtime's interactive assertion handler); this script keeps the pipe's write end open,
so the command never sees end of input, and after the command ended reads back what is left.

  --expect abort     the command must die of SIGABRT, print "ASSERTION VIOLATION", never
                     print the runtime's prompt or "CONTINUED", and leave all N bytes unread;
  --expect continue  the control: the command must have consumed input and continued
                     (prints "CONTINUED" or the prompt; fewer than N bytes left).

Usage: assert-stdin-check.py --expect abort|continue [--bytes N] [--empty-env] [--cwd DIR]
                             [--timeout S] [--log FILE] -- CMD [ARG...]
Exit status 0 when the expectation holds, 1 when not, 2 on a usage error.
Standard library only; run with python3 -I.
"""

import argparse
import fcntl
import os
import signal
import subprocess
import sys

PROMPT = "(C)ontinue"


def main() -> int:
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("--expect", choices=["abort", "continue"], required=True)
    ap.add_argument("--bytes", type=int, default=64)
    ap.add_argument("--empty-env", action="store_true")
    ap.add_argument("--cwd", default=None)
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("--log", default=None)
    ap.add_argument("cmd", nargs=argparse.REMAINDER)
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd and a.cmd[0] == "--" else a.cmd
    if not cmd or not 1 <= a.bytes <= 4096:
        ap.print_usage(sys.stderr)
        return 2

    r, w = os.pipe()
    payload = b"C" * a.bytes
    os.write(w, payload)  # fits in the pipe buffer
    env = {} if a.empty_env else None
    timed_out = False
    try:
        p = subprocess.Popen(cmd, stdin=r, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                             env=env, cwd=a.cwd, start_new_session=True)
    except OSError as e:
        print(f"assert-stdin-check: cannot start {cmd[0]}: {e}", file=sys.stderr)
        return 2
    try:
        _, err_b = p.communicate(timeout=a.timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(p.pid, signal.SIGKILL)
        _, err_b = p.communicate()
    err = err_b.decode("utf-8", "replace")

    # What is left in the pipe (our write end is still open: non-blocking read).
    fl = fcntl.fcntl(r, fcntl.F_GETFL)
    fcntl.fcntl(r, fcntl.F_SETFL, fl | os.O_NONBLOCK)
    left = b""
    while True:
        try:
            chunk = os.read(r, 65536)
        except BlockingIOError:
            break
        if not chunk:
            break
        left += chunk
    os.close(r)
    os.close(w)

    rc = p.returncode
    how = ("timed out (killed)" if timed_out else
           f"signal {signal.Signals(-rc).name}" if rc < 0 else f"exit {rc}")
    violation = "ASSERTION VIOLATION" in err
    prompted = PROMPT in err
    continued = "CONTINUED" in err
    summary = (f"{how}; {len(left)}/{a.bytes} stdin bytes left unread; "
               f"violation message: {'yes' if violation else 'no'}; "
               f"runtime prompt: {'yes' if prompted else 'no'}; "
               f"continued: {'yes' if continued else 'no'}")
    if a.log:
        with open(a.log, "w", encoding="utf-8") as f:
            f.write(f"command: {' '.join(cmd)}\n{summary}\n--- stderr ---\n{err}")

    if a.expect == "abort":
        ok = (not timed_out and rc == -signal.SIGABRT and left == payload and violation
              and not prompted and not continued)
    else:
        ok = (continued or prompted) and len(left) < a.bytes
    print(f"{'ok' if ok else 'FAIL'} (expect {a.expect}): {summary}")
    if not ok:
        for line in err.splitlines()[-12:]:
            print(f"  | {line}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
