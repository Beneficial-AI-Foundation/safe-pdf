#!/usr/bin/env bash
# M8 corpus check of the native viewer (task 8.5; Plan.md §6 Phase 8, docs/viewer-corpus.md).
# Run from the repo root.
#
#   scripts/viewer-corpus.sh [--no-build] [--json OUT] [--out DIR] [--timeout SEC]
#                            [--no-session] [--no-corpus] [--pdfjs DIR] [FILE.pdf ...]
#
# 1. Corpus pass: for every PDF (default: corpus/files/*.pdf) the compiled viewer is started
#    under its own Xvfb (window 1600x1000, continuous mode: SAFEPDF_VIEWER_VIEW=continuous) and
#    a driver (wish, talking to the viewer's Tk interpreter with Tk `send`, which the viewer keeps
#    only under the test hook SAFEPDF_VIEWER_DRIVE=1 set here, task 8.7; since task 17.4a the
#    hook exists only in the test executable `viewer-test`, which this script runs) re-opens the file
#    through File > Open (tk_getOpenFile answered by the driver) and goes through every page
#    with Go > Next page, waiting after each step until the page is on screen and no deferred
#    render is pending. The driver wraps `::safepdf::emit` (the one entry point of every Tk
#    event into the viewer) to time each event and to see which page photos (or render-error
#    texts) each one created. Per file: opened, pages, per-page time-to-display, events over
#    5 s (hangs), exit status, peak RSS (VmHWM). Hard timeout per file (--timeout, default 900 s).
# 2. Session on three papers (outline, encrypted NTSB, long): open, outline jump, search a word
#    and go to the hit, double-click it and copy, a note on half of the hit (quads), highlight,
#    a note left of it (a point), the highlight's comment, each note's editor read-only after
#    its save and closed by Escape, each note dragged by its icon (task 16.6), Save (As), close,
#    reopen the saved file and check the marks are back with the notes at their new places,
#    close, quit; then qpdf --check and the byte prefix of the saved file, and with --pdfjs DIR
#    (an installed pdfjs-dist, see scripts/pdfjs-annots.mjs; node from $NODE or PATH) what
#    pdf.js reads: the two /Text notes and the comment's /Popup at the moved places.
# Output: a table and a summary on stdout; --json OUT writes everything as JSON; --out DIR keeps
# the raw driver logs (default: a temporary directory, removed at the end).
# Needs: the viewer's test executable (lake build viewer-test), Xvfb, wish (Tk 8.6/9.0), python3; qpdf, node optional.
# Exit status: 0 when M8 holds under the thresholds of docs/viewer-corpus.md, else 1. Task 17.4b
# adds the threshold zero_refusals: every viewer run reports its capability monitor at exit
# (SAFEPDF_SMOKE_REFUSALS) with no refusal and a forged grant refused.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(dirname "$here")"
cd "$repo"

build=1 json="" outdir="" timeout_s=900 do_session=1 do_corpus=1 pdfjs=""
files=()
while [ $# -gt 0 ]; do
  case "$1" in
    --no-build) build=0 ;;
    --json) json="$2"; shift ;;
    --out) outdir="$2"; shift ;;
    --timeout) timeout_s="$2"; shift ;;
    --no-session) do_session=0 ;;
    --no-corpus) do_corpus=0 ;;
    --pdfjs) pdfjs="$2"; shift ;;
    -h|--help) sed -n '2,32p' "$0"; exit 0 ;;
    *) files+=("$1") ;;
  esac
  shift
done
if [ ${#files[@]} -eq 0 ]; then
  shopt -s nullglob
  files=(corpus/files/*.pdf)
  shopt -u nullglob
fi

# Task 17.4a: the drive hook (Tk `send`) is only in `viewer-test`, the viewer plus its test hooks.
if [ "$build" = 1 ]; then lake build viewer-test; fi
viewer="$repo/.lake/build/bin/viewer-test"
[ -x "$viewer" ] || { echo "viewer-corpus: $viewer not built" >&2; exit 1; }
command -v Xvfb >/dev/null || { echo "viewer-corpus: Xvfb missing" >&2; exit 1; }
wish=""
for w in wish9.0 wish8.6 wish; do
  if command -v "$w" >/dev/null; then wish="$w"; break; fi
done
[ -n "$wish" ] || { echo "viewer-corpus: wish (Tk) missing" >&2; exit 1; }

if [ -n "$outdir" ]; then
  mkdir -p "$outdir"; work="$(cd "$outdir" && pwd)"; keep=1
else
  work="$(mktemp -d)"; keep=0
fi
xvfb_pid=""
viewer_pid=""
cleanup() {
  [ -n "$viewer_pid" ] && kill -9 "$viewer_pid" 2>/dev/null || true
  [ -n "$xvfb_pid" ] && kill "$xvfb_pid" 2>/dev/null || true
  if [ "$keep" = 0 ]; then rm -rf "$work"; fi
}
trap cleanup EXIT

# ---------------------------------------------------------------------------------------------
# The driver (Tcl, run by wish on the viewer's display). Arguments:
#   corpus OUT FILE VIEWER_PID
#   session OUT FILE VIEWER_PID WORD NOTE_TEXT
# Writes tab-separated records into OUT (line-buffered, so a timeout keeps what was done).
cat > "$work/driver.tcl" <<'TCL'
wm withdraw .
lassign $argv mode out file vpid word notetext
set fh [open $out w]
fconfigure $fh -buffering line -encoding utf-8
proc rec {args} { puts $::fh [join $args "\t"] }
proc ms {us} { format %.3f [expr {$us / 1000.0}] }
proc now {} { clock microseconds }
proc hwm {} {
  set kb 0
  catch {
    set f [open /proc/$::vpid/status]
    foreach l [split [read $f] \n] { if {[regexp {^VmHWM:\s+(\d+)} $l -> kb]} break }
    close $f
  }
  return $kb
}
# v SCRIPT: evaluate SCRIPT in the viewer (fatal when the viewer is gone).
proc v {script} {
  if {[catch {send $::app $script} r]} {
    if {[string match "*no application named*" $r] || [string match "*target application died*" $r]} {
      rec fatal send-failed $r
      rec hwm [hwm]
      exit 2
    }
    error $r
  }
  return $r
}
# Wait for the viewer's interpreter (the first `send` returns once its event loop runs, i.e.
# after the initial open and first render).
set t0 [now]
set app ""
while {$app eq ""} {
  foreach i [winfo interps] { if {$i ne [tk appname] && [string match tk* $i]} { set app $i } }
  if {$app eq ""} {
    if {[now] - $t0 > 120000000} { rec fatal no-interp; exit 2 }
    if {![file exists /proc/$vpid]} { rec fatal viewer-exited-at-start; exit 2 }
    after 50
  }
}
v {update}
rec connect_ms [ms [expr {[now] - $t0}]]
rec status0 [v {.status cget -text}]

# Instrumentation inside the viewer: every Tk event reaches the viewer through
# ::safepdf::emit; the wrapper times it and records the pages it put on screen.
v {
  namespace eval ::m85 { variable log {} }
  proc ::m85::shown {} {
    set r {}
    foreach c [info commands ::safepdf::pg*] { if {[regexp {pg(\d+)$} $c -> n]} { lappend r $n } }
    foreach i [.c find withtag perr] {
      foreach t [.c gettags $i] { if {[regexp {^e(\d+)$} $t -> n]} { lappend r e$n } }
    }
    return $r
  }
  # Pages put on screen during the current event: a page photo created
  # (image create photo ::safepdf::pgN) or a render-error text (tags "perr eN").
  set ::m85::new {}
  proc ::m85::imgTrace {cmd code res op} {
    if {[lrange $cmd 0 1] eq {image create} && [regexp {::safepdf::pg(\d+)$} [lindex $cmd 3] -> n]} {
      lappend ::m85::new $n
    }
  }
  proc ::m85::canvasTrace {cmd code res op} {
    if {[lindex $cmd 1] eq "create" && [lsearch -exact $cmd -tags] >= 0} {
      set tags [lindex $cmd [expr {[lsearch -exact $cmd -tags] + 1}]]
      if {"perr" in $tags} {
        foreach t $tags { if {[regexp {^e(\d+)$} $t -> n]} { lappend ::m85::new e$n } }
      }
    }
  }
  trace add execution image leave ::m85::imgTrace
  trace add execution .c leave ::m85::canvasTrace
  rename ::safepdf::emit ::m85::emit0
  proc ::safepdf::emit {args} {
    set outer $::m85::new
    set ::m85::new {}
    # ::safepdf::ttd(N): ms from the request of page N's render to its display (task 8.8:
    # renders run on worker threads and are shown by a later `poll` event).
    set outerTtd [array get ::safepdf::ttd]
    array unset ::safepdf::ttd
    set t0 [clock microseconds]
    set code [catch {::m85::emit0 {*}$args} res opts]
    set dt [expr {[clock microseconds] - $t0}]
    lappend ::m85::log [list $t0 $dt $args $::m85::new [array get ::safepdf::ttd]]
    array set ::safepdf::ttd $outerTtd
    set ::m85::new [concat $outer $::m85::new]
    return -options $opts $res
  }
  proc ::m85::busy {} {
    foreach id [after info] {
      set script [lindex [after info $id] 0]
      if {[string match *renderMore* $script] || [string match {*emit poll*} $script]} { return 1 }
    }
    return 0
  }
  proc ::m85::cur {} {
    if {[regexp {: page (?:[^,]* \()?(\d+)/(\d+)} [.status cget -text] -> p n]} { return [list $p $n] }
    return {0 0}
  }
  proc ::tk_getOpenFile {args} { return $::m85::path }
  set ::safepdf::autoAnswer {}
  # The current search hit's box: orange (#ffa500 since task 10.10), a stippled rectangle on
  # X11 or a translucent photo ::safepdf::tint_ffa500_* where the canvas has no stipples.
  proc ::m85::curHit {} {
    foreach i [.c find withtag hit] {
      switch -- [.c type $i] {
        rectangle {
          if {[string tolower [.c itemcget $i -fill]] in {orange #ffa500}} { return [.c bbox $i] }
        }
        image {
          if {[string match *tint_ffa500_* [.c itemcget $i -image]]} { return [.c bbox $i] }
        }
      }
    }
    return {}
  }
  # Whether a render is pending, page index P's place on the canvas and its photo's width.
  proc ::m85::place {p} {
    set w 0
    catch {set w [image width ::safepdf::pg$p]}
    list [::m85::busy] [.c coords p$p] $w
  }
  # The note editor (task 16.4): closed, view (read-only) or edit.
  proc ::m85::noteState {} {
    if {![winfo exists .note.t]} { return closed }
    if {[.note.t cget -state] eq "disabled"} { return view }
    return edit
  }
  # The canvas box of note ID's icon (items tagged note and mID; {} when it is not drawn as a
  # canvas item: a saved note's icon is drawn by the renderer, a comment's by the viewer).
  proc ::m85::iconBox {id} { .c bbox "note&&m$id" }
  # The ids of the notes whose icons are canvas items.
  proc ::m85::noteIds {} {
    set r {}
    foreach i [.c find withtag note] {
      foreach t [.c gettags $i] { if {[regexp {^m(\d+)$} $t -> k] && $k ni $r} { lappend r $k } }
    }
    return $r
  }
  # The dashed quads of note ID (canvas rectangles; a note anchored to text quads has them).
  proc ::m85::dashed {id} {
    set n 0
    foreach i [.c find withtag m$id] {
      if {[.c type $i] eq "rectangle" && [.c itemcget $i -dash] ne ""} { incr n }
    }
    return $n
  }
}
# open PATH: File > Open with the dialog answered; returns the event time in microseconds.
proc vopen {path} {
  v [list set ::m85::path $path]
  v {set ::m85::log {}}
  set t [now]
  v {.menubar.file invoke {Open...}}
  return [expr {[now] - $t}]
}
# Waits until page index P is on screen (photo or error text) and no deferred render is
# pending; returns the microseconds until P was first seen on screen, or -1 after LIMIT us.
proc waitPage {p t limit} {
  set seen -1
  while 1 {
    lassign [v {list [::m85::shown] [::m85::busy]}] sh busy
    if {$seen < 0 && ($p in $sh || "e$p" in $sh)} { set seen [expr {[now] - $t}] }
    if {$seen >= 0 && !$busy} { return $seen }
    if {[now] - $t > $limit} { return $seen }
    after 2
  }
}
proc dumpLog {} {
  foreach e [v {set ::m85::log}] {
    lassign $e t0 dt args new ttd
    rec ev [ms $dt] $new $args $ttd
  }
  v {set ::m85::log {}}
}
proc status {} { v {.status cget -text} }
proc finish {code} {
  rec hwm [hwm]
  catch {send -async $::app {destroy .}}
  close $::fh
  exit $code
}

if {$mode eq "corpus"} {
  set dt [vopen $file]
  set st [status]
  rec open_ms [ms $dt] $st
  lassign [v ::m85::cur] cur n
  rec pages $n
  if {$n == 0} { dumpLog; finish 0 }
  set seen [waitPage 0 [now] 60000000]
  rec page 1 [ms 0] $st
  dumpLog
  for {set i 1} {$i < $n} {incr i} {
    set t [now]
    v {.menubar.go invoke {Next page}}
    set seen [waitPage $i $t 60000000]
    lassign [v ::m85::cur] cur _
    rec page [expr {$i + 1}] [expr {$seen < 0 ? -1 : [ms $seen]}] $cur [status]
    dumpLog
    if {$i % 10 == 0} { rec hwm [hwm] }
  }
  finish 0
}

# ---- session ----
proc winOf {cx cy} {
  list [expr {round($cx - [v {.c canvasx 0}])}] [expr {round($cy - [v {.c canvasy 0}])}]
}
proc click {x y {b 1}} {
  v [list event generate .c <ButtonPress-$b> -x $x -y $y]
  v [list event generate .c <ButtonRelease-$b> -x $x -y $y]
}
proc pixelAt {p x0 y0 x1 y1} {
  # The lightest pixel of page index p's photo in the box (x0, y0)-(x1, y1) relative to the photo (a 7x3
  # grid inside it): the paper under a highlight, not a glyph.
  set best none; set bs -1
  foreach fx {0.1 0.25 0.4 0.5 0.6 0.75 0.9} {
    foreach fy {0.2 0.5 0.8} {
      set x [expr {round($x0 + $fx * ($x1 - $x0))}]
      set y [expr {round($y0 + $fy * ($y1 - $y0))}]
      if {[catch {v [list ::safepdf::pg$p get $x $y]} px]} continue
      lassign $px r g b
      if {$r + $g + $b > $bs} { set bs [expr {$r + $g + $b}]; set best $px }
    }
  }
  return $best
}
# yellowish R G B: a highlight on paper (blue clearly below red and green).
proc yellowish {px} {
  if {[llength $px] != 3} { return 0 }
  lassign $px r g b
  expr {$r > 200 && $g > 200 && $b < $r - 60}
}
set ok 1
proc check {name cond detail} {
  rec step $name [expr {$cond ? "ok" : "FAIL"}] $detail
  if {!$cond} { set ::ok 0 }
}
# Event times for the note steps: each press 2 s after the previous one (never a double click
# unless meant).
set tm 20000000
proc tick {} { incr ::tm 2000 }
# A press at window (X, Y), motion in four steps to (X + DX, Y + DY), the release there; returns
# the status line after the release.
proc dragWin {x y dx dy} {
  set t [tick]
  v [list event generate .c <ButtonPress-1> -x $x -y $y -time $t]
  for {set i 1} {$i <= 4} {incr i} {
    v [list event generate .c <Motion> -x [expr {$x + $dx * $i / 4}] -y [expr {$y + $dy * $i / 4}] \
      -state 256 -time [expr {$t + 50 * $i}]]
  }
  set ex [expr {$x + $dx}]; set ey [expr {$y + $dy}]
  v "[list event generate .c <ButtonRelease-1> -x $ex -y $ey -state 256 -time [expr {$t + 300}]]; update; .status cget -text"
}
# Key KEY in the note editor's text (the editor's bindings: Return saves, Escape).
proc noteKey {key} {
  v [list focus -force .note.t]
  v update
  v "[list event generate .note.t <$key>]; update; .status cget -text"
}
# Saves the open note editor's text with Return (task 16.4: the editor stays open read-only),
# then Escape closes it. Records step NAME: saved, read-only after the save, closed after Escape.
proc noteReturnEscape {name} {
  set sst [noteKey Key-Return]
  set m1 [v ::m85::noteState]
  noteKey Key-Escape
  set m2 [v ::m85::noteState]
  check $name [expr {[string match "*note saved*" $sst] && $m1 eq "view" && $m2 eq "closed"}] \
    "$sst; after Return: $m1; after Escape: $m2"
}
# Drags the icon of note ID (on page index P) by about (|DX|, |DY|) pixels towards the middle of
# the canvas window; records step NAME (the icon follows, the status says moved; with LEADERS,
# the number of dashed leader lines wanted after the move) and returns the icon's new box
# (fracBox; {} on failure).
proc moveNote {name id p dx dy leaders} {
  set b0 [v [list ::m85::iconBox $id]]
  if {[llength $b0] != 4} { check $name 0 "the icon of note $id is not drawn"; return {} }
  lassign $b0 a0 b0y a1 b1y
  lassign [winOf [expr {($a0 + $a1) / 2.0}] [expr {($b0y + $b1y) / 2.0}]] wx wy
  if {$wx > [v {winfo width .c}] / 2} { set dx [expr {-$dx}] }
  if {$wy > [v {winfo height .c}] / 2} { set dy [expr {-$dy}] }
  set st [dragWin $wx $wy $dx $dy]
  set b1 [v [list ::m85::iconBox $id]]
  set nl [v {llength [.c find withtag leader]}]
  set moved 0
  if {[llength $b1] == 4} {
    lassign $b1 c0 d0 c1 d1
    set moved [expr {abs($c0 - $a0 - $dx) <= 3 && abs($d0 - $b0y - $dy) <= 3}]
  }
  check $name [expr {$moved && [string match "*moved*" $st] && $nl == $leaders}] \
    "dragged ($dx, $dy) px: icon $b0 -> $b1; $nl leader line(s); $st"
  if {!$moved} { return {} }
  return [fracBox $p $b1]
}
# Canvas box B relative to page index P's photo, as fractions of the photo's size (the zoom
# may differ after reopening: Fit page follows the window's height, which the find bar
# changes).
proc fracBox {p b} {
  lassign [v [list .c coords p$p]] ix iy
  set w [v [list image width ::safepdf::pg$p]]; set h [v [list image height ::safepdf::pg$p]]
  lassign $b x0 y0 x1 y1
  list [expr {($x0 - $ix) / double($w)}] [expr {($y0 - $iy) / double($h)}] \
    [expr {($x1 - $ix) / double($w)}] [expr {($y1 - $iy) / double($h)}]
}
# Waits until no render is pending and page index P's place has stayed the same for 300 ms
# (at most 30 s).
proc settle {p} {
  set prev {}
  set t [now]
  while {[now] - $t < 30000000} {
    v update
    lassign [v [list ::m85::place $p]] busy pc pw
    if {!$busy && [list $pc $pw] eq $prev} return
    set prev [list $pc $pw]
    after 300
  }
}
# Fraction box F (fracBox) as canvas coordinates now.
proc canvasBox {p f} {
  lassign [v [list .c coords p$p]] ix iy
  lassign [photoBox $p $f] a b c d
  list [expr {$a + $ix}] [expr {$b + $iy}] [expr {$c + $ix}] [expr {$d + $iy}]
}
# Fraction box F (fracBox) as pixels of page index P's photo now.
proc photoBox {p f} {
  set w [v [list image width ::safepdf::pg$p]]; set h [v [list image height ::safepdf::pg$p]]
  lassign $f a b c d
  list [expr {$a * $w}] [expr {$b * $h}] [expr {$c * $w}] [expr {$d * $h}]
}
# The lightest pixel inside the middle of icon box F (fracBox of page P): the note's fill
# where the renderer drew the icon, paper where it did not.
proc iconPixel {p f} {
  lassign [photoBox $p $f] x0 y0 x1 y1
  set mx [expr {($x1 - $x0) / 4.0}]; set my [expr {($y1 - $y0) / 4.0}]
  pixelAt $p [expr {$x0 + $mx}] [expr {$y0 + $my}] [expr {$x1 - $mx}] [expr {$y1 - $my}]
}
set dt [vopen $file]
set st [status]
lassign [v ::m85::cur] cur n
check open [expr {$n > 0}] "[ms $dt] ms; $st"
# Outline: the entry at about a third of the list whose row is visible; click it.
set panes [v {.pw panes}]
set nOl [llength [v {.ol.t tag names}]]
set jumped 0
set olDetail "no outline"
if {[string match *.ol* $panes]} {
  set ids {}
  foreach t [v {.ol.t tag names}] { if {[regexp {^o(\d+)$} $t -> k]} { lappend ids $k } }
  set ids [lsort -integer $ids]
  set olDetail "[llength $ids] entries"
  set start [expr {[llength $ids] / 3}]
  foreach k [concat [lrange $ids $start end] [lrange $ids 0 [expr {$start - 1}]]] {
    set r [v [list .ol.t tag ranges o$k]]
    if {$r eq ""} continue
    v [list .ol.t see [lindex $r 0]]
    v {update idletasks}
    set bb [v [list .ol.t bbox [lindex $r 0]]]
    if {[llength $bb] != 4} continue
    lassign $bb x y w h
    set title [v [list .ol.t get [lindex $r 0] [lindex $r 1]]]
    set before [lindex [v ::m85::cur] 0]
    set t [now]
    v [list event generate .ol.t <ButtonRelease-1> -x [expr {$x + $w / 2}] -y [expr {$y + $h / 2}]]
    set after [lindex [v ::m85::cur] 0]
    waitPage [expr {$after - 1}] $t 60000000
    if {$after != $before} {
      set jumped 1
      set olDetail "[llength $ids] entries; o$k \"[string trim $title]\": page $before -> $after ([ms [expr {[now] - $t}]] ms)"
      break
    }
  }
}
check outline-jump $jumped $olDetail
# Search: Ctrl+F, the word, Enter; then F3 once (second hit) if there is one.
v {::safepdf::showFind; focus -force .find.e; update}
v [list set ::safepdf::query $word]
set t [now]
# The status is read in the same `send` as the key: a deferred render may replace it later.
set fst [v {event generate .find.e <Key-Return>; .status cget -text}]
if {[regexp {hit 1/(\d+)} $fst -> nh] && $nh > 1} {
  set fst [v {event generate .find.e <Key-F3>; .status cget -text}]
}
set hp [lindex [v ::m85::cur] 0]
regexp {on page (\d+)} $fst -> hp
waitPage [expr {$hp - 1}] $t 60000000
check search [regexp {hit \d+/\d+ on page} $fst] "[ms [expr {[now] - $t}]] ms; $fst"
# The current hit (orange) box; a double click on it selects the word, Ctrl+C copies.
# Let the layout settle (the find bar changes the canvas size; with Fit page also the zoom,
# and the page is laid out again and rendered later) before reading the box. Then the find
# bar is closed before the first click: since task 10.6 a press on the page closes it (a
# transient), which would lay the page out again under the double click. The box is kept
# relative to the page's photo (fracBox) and found again after the bar has gone.
set p [expr {$hp - 1}]
settle $p
set hb [v ::m85::curHit]
if {[llength $hb] == 4} {
  set hbf [fracBox $p $hb]
  v {::safepdf::hideFind; update}
  settle $p
  set hb [canvasBox $p $hbf]
}
set copied ""
# Task 16.6: the notes made below, their icon boxes after the move (fracBox; the point note's
# also before it), for the checks after reopening.
set qbox {}; set nbox0 {}; set nbox {}; set cbox {}
set qtext "Quad note on $word"
set ctext "Comment on $word"
if {[llength $hb] == 4} {
  lassign $hb x0 y0 x1 y1
  set cx [expr {($x0 + $x1) / 2.0}]; set cy [expr {($y0 + $y1) / 2.0}]
  # A word inside the hit: just right of its left edge (a phrase may span words).
  set wx [expr {$x0 + min(6, ($x1 - $x0) / 2.0)}]
  lassign [winOf $wx $cy] wx wy
  v {focus -force .c}
  set tm 5000000
  v [list event generate .c <ButtonPress-1> -x $wx -y $wy -time $tm]
  v [list event generate .c <ButtonRelease-1> -x $wx -y $wy -time [expr {$tm + 10}]]
  v [list event generate .c <ButtonPress-1> -x $wx -y $wy -time [expr {$tm + 60}]]
  set sst [v "[list event generate .c <ButtonRelease-1> -x $wx -y $wy -time [expr {$tm + 70}]]; .status cget -text"]
  v {clipboard clear}
  v {focus -force .c; update; event generate .c <Control-Key-c>}
  catch {set copied [v {clipboard get}]}
  set w0 [string tolower [lindex [split $word] 0]]
  check select-copy [expr {[string first $w0 [string tolower $copied]] >= 0}] "clipboard \"$copied\"; $sst"
  # Task 16.6, a note on text (anchored to quads): select the second half of the hit by a drag,
  # right click inside the selection, Add note...; Return saves (the editor stays open
  # read-only), Escape closes it; then its icon is dragged away (the quads stay, a dashed
  # leader line joins them). The first half stays clear for the double click below.
  lassign [winOf [expr {$cx + 1}] $cy] ax ay
  lassign [winOf [expr {$x1 - 1}] $cy] bx by
  dragWin $ax $ay [expr {$bx - $ax}] 0
  set nsel [v {llength [.c find withtag sel]}]
  lassign [winOf [expr {($cx + $x1) / 2.0}] $cy] qx qy
  v [list event generate .c <ButtonPress-3> -x $qx -y $qy]
  v {.pop unpost; catch {grab release [grab current]}}
  v {.pop invoke {Add note...}}
  v {update idletasks}
  set qid {}
  if {[v ::m85::noteState] eq "edit"} {
    set qid [v {set ::safepdf::noteId}]
    v [list .note.t insert end $qtext]
  }
  set nq [expr {$qid eq "" ? 0 : [v [list ::m85::dashed $qid]]}]
  check quad-note [expr {$qid ne "" && $nsel > 0 && $nq > 0}] \
    "selection items $nsel; note \"$qid\" opened in edit; its dashed quads: $nq"
  if {$qid ne ""} {
    noteReturnEscape quad-note-modes
    set qbox [moveNote quad-note-move $qid $p 40 70 1]
  }
  # Highlight the word (a double click again, key h), then a note at a point left of the hit.
  set t2 [tick]
  v [list event generate .c <ButtonPress-1> -x $wx -y $wy -time $t2]
  v [list event generate .c <ButtonRelease-1> -x $wx -y $wy -time [expr {$t2 + 10}]]
  v [list event generate .c <ButtonPress-1> -x $wx -y $wy -time [expr {$t2 + 60}]]
  v [list event generate .c <ButtonRelease-1> -x $wx -y $wy -time [expr {$t2 + 70}]]
  set hst [v {focus -force .c; update; event generate .c <Key-h>; .status cget -text}]
  set marks [v {llength [.c find withtag mark]}]
  # The hit box relative to its page photo (the page may sit elsewhere after reopening).
  set rb [fracBox $p $hb]
  set pxBefore [pixelAt $p {*}[photoBox $p $rb]]
  check highlight [expr {[string match "*highlighted*" $hst] && [yellowish $pxBefore]}] "$hst; pixel $pxBefore; box $hb on [v [list .c coords p$p]]"
  lassign [winOf [expr {max(5, $x0 - 40)}] $cy] nx ny
  v [list event generate .c <ButtonPress-3> -x $nx -y $ny]
  # Not in smoke mode the context menu is posted with a grab: unpost it, invoke the entry.
  v {.pop unpost; catch {grab release [grab current]}}
  v {.pop invoke {Add note...}}
  v {update idletasks}
  set noted [v {winfo exists .note.t}]
  set nid {}
  if {$noted} {
    set nid [v {set ::safepdf::noteId}]
    v [list .note.t insert end $notetext]
    set nst [v {.note.b.save invoke; .status cget -text}]
  } else {
    set nst [status]
  }
  check note [expr {$noted && [string match "*note saved*" $nst]}] $nst
  # Task 16.6: after Save the editor stays open read-only (task 16.4); Escape closes it. Then
  # the note is dragged by its icon.
  if {$noted} {
    set m1 [v ::m85::noteState]
    v {focus -force .note.t; update}
    v {event generate .note.t <Key-Escape>; update}
    set m2 [v ::m85::noteState]
    check note-modes [expr {$m1 eq "view" && $m2 eq "closed"}] "after Save: $m1; after Escape: $m2"
    set b [v [list ::m85::iconBox $nid]]
    if {[llength $b] == 4} { set nbox0 [fracBox $p $b] }
    set nbox [moveNote note-move $nid $p 60 40 [expr {$qbox eq "" ? 0 : 1}]]
  }
  # Task 16.6, the highlight's comment: a click on the highlight selects it, Edit > Add note...
  # adds its comment (anchored to its quads); Return, Escape; its icon is dragged away (it
  # stays the highlight's comment: the status says so, and a second leader line is drawn).
  lassign [winOf [expr {$x0 + 2}] $cy] hx hy
  set t2 [tick]
  v [list event generate .c <ButtonPress-1> -x $hx -y $hy -time $t2]
  set selst [v "[list event generate .c <ButtonRelease-1> -x $hx -y $hy -time [expr {$t2 + 10}]]; update; .status cget -text"]
  v {.menubar.edit invoke {Add note...}}
  v {update idletasks}
  set cid {}
  if {[v ::m85::noteState] eq "edit"} {
    set cid [v {set ::safepdf::noteId}]
    v [list .note.t insert end $ctext]
  }
  check comment [expr {$cid ne "" && [string match "*selected*" $selst] && [v [list ::m85::dashed $cid]] > 0}] \
    "click on the highlight: $selst; comment \"$cid\" opened in edit"
  if {$cid ne ""} {
    noteReturnEscape comment-modes
    set cbox [moveNote comment-move $cid $p 90 25 [expr {($qbox eq "" ? 0 : 1) + 1}]]
    if {![string match "*comment moved*" [status]]} { check comment-tie 0 "status \"[status]\"" }
  }
  foreach {k b} [list quad $qbox point $nbox point0 $nbox0 comment $cbox] { rec notebox $k $p {*}$b }
  rec notetext quad $qtext
  rec notetext point $notetext
  rec notetext comment $ctext
} else {
  check select-copy 0 "no current hit box"
}
v {::safepdf::hideFind; update}
set title [v {wm title .}]
check unsaved-mark [string match "\\* *" $title] "title \"$title\""
# Save (Ctrl+S): since task 9.r2 the first save into the opened file asks Overwrite / Save
# As... / Cancel; the driver answers Save As... and FILE-annotated.pdf in the Save As dialog
# (::safepdf::autoAnswer, ::safepdf::autoPath), so the original stays a byte prefix of the
# saved file; then the viewer opens the saved file.
set target [file rootname $file]-annotated.pdf
v {set ::safepdf::lastAsk {}}
v [list set ::safepdf::autoAnswer saveas]
v [list set ::safepdf::autoPath $target]
set t [now]
set sst [v {focus -force .c; update; event generate .c <Control-Key-s>; .status cget -text}]
set saved [string match "saved *" $sst]
rec save_ms [ms [expr {[now] - $t}]]
v {set ::safepdf::autoAnswer {}; set ::safepdf::autoPath {}}
check save $saved "$sst; asked \"[v {set ::safepdf::lastAsk}]\""
# Close (Ctrl+W; unsaved marks are discarded if the save failed), reopen the saved file.
v {set ::safepdf::autoAnswer no}
v {focus -force .c; update; event generate .c <Control-Key-w>}
# The window title without a document: SafePDF (Menu.appName; safe-pdf before task 10.1b).
check close [expr {[v {wm title .}] in {SafePDF safe-pdf}}] "title \"[v {wm title .}]\""
v {set ::safepdf::autoAnswer {}}
if {$saved} {
  set dt [vopen $target]
  set rst [status]
  set nm 0
  regexp {(\d+) saved marks} $rst -> nm
  # The highlight is drawn by the renderer now: go to the hit's page and read the pixel.
  # (Go > Next page until the hit's page: page labels make Ctrl+G ambiguous.)
  set t [now]
  for {set k 1} {$k < $hp} {incr k} { v {.menubar.go invoke {Next page}} }
  waitPage $p $t 60000000
  set pxAfter [pixelAt $p {*}[photoBox $p $rb]]
  check reopen-marks [expr {$nm >= 2 && [yellowish $pxAfter]}] "[ms $dt] ms; $nm saved marks; pixel at the highlight $pxAfter (before save $pxBefore); page at [v [list .c coords p$p]]; $rst"
  # Task 16.6: the moved notes are back at their new places. The two notes are /Text
  # annotations whose icons the renderer draws from their appearance streams: the note's fill
  # at the new place, paper where the point note was before its move. The comment's icon is a
  # canvas item again at its moved place (the highlight's /Popup /Rect), and both notes on
  # quads have their leader lines.
  if {$nbox ne "" && $qbox ne "" && $cbox ne ""} {
    set pxN [iconPixel $p $nbox]
    set pxN0 [iconPixel $p $nbox0]
    set pxQ [iconPixel $p $qbox]
    set ids [v ::m85::noteIds]
    set cb {}
    if {[llength $ids] == 1} { set cb [photoBox $p [fracBox $p [v [list ::m85::iconBox [lindex $ids 0]]]]] }
    set cok [expr {[llength $cb] == 4}]
    if {$cok} {
      foreach a $cb b [photoBox $p $cbox] { if {abs($a - $b) > 3} { set cok 0 } }
    }
    set nl [v {llength [.c find withtag leader]}]
    check reopen-moved [expr {$nm >= 4 && [yellowish $pxN] && ![yellowish $pxN0] && [yellowish $pxQ] && $cok && $nl == 2}] \
      "$nm saved marks; note fill at its new place $pxN, at its old place $pxN0; quad note fill $pxQ; comment icon $cb (moved to [photoBox $p $cbox]); $nl leader line(s)"
  }
  v {focus -force .c; update; event generate .c <Control-Key-w>}
}
rec target $target
dumpLog
rec hwm [hwm]
v {set ::safepdf::autoAnswer no}
catch {send -async $::app {::safepdf::emit quit}}
rec result [expr {$ok ? "ok" : "FAIL"}]
close $fh
exit 0
TCL

# ---------------------------------------------------------------------------------------------
# The pdf.js check of a session's saved file (--pdfjs, task 16.6): LOG (the driver's records
# `notebox KIND PAGE f0 f1 f2 f3`, the icon boxes after the moves as fractions of the page
# photo, y down, and `notetext KIND TEXT`) against what scripts/pdfjs-annots.mjs printed. The
# two notes must be /Text annotations with their texts and appearances whose /Rect has the
# moved icon's centre (within 3 units); the highlight must carry the comment as /Contents and a
# /Popup whose /Rect is the moved icon box (14 x 14, same centre). Prints "ok (...)" or
# "FAIL ...".
cat > "$work/pdfjs-check.py" <<'PY'
import json, re, sys

log, out = sys.argv[1], sys.argv[2]
boxes, texts = {}, {}
for line in open(log, encoding="utf-8", errors="replace"):
    r = line.rstrip("\n").split("\t")
    if r[0] == "notebox" and len(r) == 7:
        boxes[r[1]] = (int(r[2]), [float(x) for x in r[3:]])
    elif r[0] == "notetext" and len(r) >= 3:
        texts[r[1]] = "\t".join(r[2:])
views, annots = {}, []
for line in open(out, encoding="utf-8", errors="replace"):
    m = re.match(r"page (\d+): view=([-0-9.,]+)$", line.strip())
    if m:
        views[int(m.group(1))] = [float(x) for x in m.group(2).split(",")]
        continue
    m = re.match(r"page (\d+): (\w+) id=(\S+) .*?rect=([-0-9.,]*) hasAppearance=(\w+) "
                 r'contents=("(?:[^"\\]|\\.)*")(.*)$', line.strip())
    if m:
        pr = re.search(r"popupRef=(\S+)", m.group(7))
        annots.append({"page": int(m.group(1)), "type": m.group(2), "id": m.group(3),
                       "rect": [float(x) for x in m.group(4).split(",") if x],
                       "ap": m.group(5) == "true", "contents": json.loads(m.group(6)),
                       "popup": pr.group(1) if pr else None})
errs, got = [], []
if set(boxes) < {"quad", "point", "comment"}:
    print("FAIL the session made no moved notes to check")
    sys.exit(0)


def centre_of(kind):
    page, f = boxes[kind]
    x0, y0, x1, y1 = views.get(page + 1, [0, 0, 0, 0])
    w, h = x1 - x0, y1 - y0
    return page + 1, ((x0 + w * (f[0] + f[2]) / 2), (y1 - h * (f[1] + f[3]) / 2))


def near(rect, c):
    return len(rect) == 4 and abs((rect[0] + rect[2]) / 2 - c[0]) <= 3 and abs((rect[1] + rect[3]) / 2 - c[1]) <= 3


def fmt(rect):
    return "[" + " ".join("%.1f" % v for v in rect) + "]"


for kind in ("point", "quad"):
    page, c = centre_of(kind)
    a = [x for x in annots if x["page"] == page and x["type"] == "Text" and x["contents"] == texts.get(kind)]
    if len(a) != 1:
        errs.append("%s note: %d /Text with its contents on page %d" % (kind, len(a), page))
    elif not (a[0]["ap"] and near(a[0]["rect"], c)):
        errs.append("%s note: /Rect %s (appearance %s), moved icon centre (%.1f, %.1f)" % (kind, fmt(a[0]["rect"]), a[0]["ap"], *c))
    else:
        got.append("%s Text %s" % (kind, fmt(a[0]["rect"])))
page, c = centre_of("comment")
hs = [x for x in annots if x["page"] == page and x["type"] == "Highlight" and x["contents"] == texts.get("comment")]
pops = {x["id"]: x for x in annots if x["type"] == "Popup"}
if len(hs) != 1:
    errs.append("comment: %d /Highlight with its /Contents on page %d" % (len(hs), page))
elif hs[0]["popup"] not in pops:
    errs.append("comment: the highlight's /Popup %s is not listed" % hs[0]["popup"])
else:
    r = pops[hs[0]["popup"]]["rect"]
    if not (near(r, c) and abs(r[2] - r[0] - 14) <= 0.5 and abs(r[3] - r[1] - 14) <= 0.5):
        errs.append("comment: /Popup /Rect %s, moved icon centre (%.1f, %.1f)" % (fmt(r), *c))
    else:
        got.append("Highlight /Contents + Popup %s" % fmt(r))
print(("FAIL " + "; ".join(errs)) if errs else "ok (" + "; ".join(got) + ")")
PY

# ---------------------------------------------------------------------------------------------
# start_x: starts Xvfb on a free display (sets $disp, $xvfb_pid).
start_x() {
  local n
  for n in $(seq 140 199); do
    if [ ! -e "/tmp/.X11-unix/X$n" ] && [ ! -e "/tmp/.X$n-lock" ]; then
      Xvfb ":$n" -screen 0 1700x1100x24 -nolisten tcp >"$work/xvfb.log" 2>&1 &
      xvfb_pid=$!
      local k
      for k in $(seq 1 100); do
        [ -S "/tmp/.X11-unix/X$n" ] && { disp=":$n"; return 0; }
        kill -0 "$xvfb_pid" 2>/dev/null || break
        sleep 0.05
      done
      kill "$xvfb_pid" 2>/dev/null || true
      wait "$xvfb_pid" 2>/dev/null || true
      xvfb_pid=""
    fi
  done
  echo "viewer-corpus: cannot start Xvfb" >&2
  return 1
}
stop_x() {
  if [ -n "$xvfb_pid" ]; then
    kill "$xvfb_pid" 2>/dev/null || true
    wait "$xvfb_pid" 2>/dev/null || true
    xvfb_pid=""
  fi
}

# run_one MODE FILE LOG [WORD NOTE]: viewer + driver on a fresh Xvfb; writes LOG and LOG.meta
# (viewer exit status, driver exit status, wall time).
run_one() {
  local mode="$1" file="$2" log="$3" word="${4:-}" note="${5:-}"
  local abs
  abs="$(cd "$(dirname "$file")" && pwd)/$(basename "$file")"
  start_x
  local t0 t1 vrc drc
  t0=$(date +%s.%N)
  env -u DISPLAY DISPLAY="$disp" SAFEPDF_VIEWER_DRIVE=1 SAFEPDF_VIEWER_GEOMETRY=1600x1000 \
    SAFEPDF_VIEWER_VIEW=continuous SAFEPDF_SMOKE_REFUSALS="$log.refusals" \
    "$viewer" "$abs" >"$log.stdout" 2>"$log.stderr" &
  viewer_pid=$!
  drc=0
  env -u DISPLAY DISPLAY="$disp" timeout -k 5 "$timeout_s" "$wish" "$work/driver.tcl" \
    "$mode" "$log" "$abs" "$viewer_pid" "$word" "$note" >"$log.driver" 2>&1 || drc=$?
  # The driver asked the viewer to close; give it 20 s, then kill it.
  local k
  for k in $(seq 1 200); do
    kill -0 "$viewer_pid" 2>/dev/null || break
    sleep 0.1
  done
  if kill -0 "$viewer_pid" 2>/dev/null; then
    kill -9 "$viewer_pid" 2>/dev/null || true
    echo "killed" >>"$log.stderr.note"
  fi
  vrc=0
  wait "$viewer_pid" 2>/dev/null || vrc=$?
  viewer_pid=""
  t1=$(date +%s.%N)
  stop_x
  printf 'viewer_rc\t%s\ndriver_rc\t%s\nwall_s\t%s\n' "$vrc" "$drc" \
    "$(python3 -I -c 'import sys; print(round(float(sys.argv[2]) - float(sys.argv[1]), 3))' "$t0" "$t1")" \
    >"$log.meta"
}

commit="$(git rev-parse --short HEAD 2>/dev/null || echo unknown)"
if [ -n "$(git status --porcelain --untracked-files=no 2>/dev/null)" ]; then commit="$commit+dirty"; fi

if [ "$do_corpus" = 1 ]; then
  mkdir -p "$work/corpus"
  : >"$work/corpus/list"
  i=0
  for f in "${files[@]}"; do
    i=$((i + 1))
    name="$(basename "$f" .pdf)"
    printf '[%d/%d] %s ... ' "$i" "${#files[@]}" "$name"
    run_one corpus "$f" "$work/corpus/$name.log"
    printf '%s\t%s\n' "$name" "$f" >>"$work/corpus/list"
    tail -n 3 "$work/corpus/$name.log.meta" | tr '\n' ' '
    echo
  done
fi

# The session: (file, word to search, note text).
session=(
  "corpus/files/arxiv-2201.11903.pdf|arithmetic|Outline paper: note [1] \$x {y} ü"
  "corpus/files/www.ntsb.gov-AIR2201.pdf|airplane|Encrypted NTSB file: note"
  "corpus/files/arxiv-2303.08774.pdf|benchmark|Long paper: note"
)
if [ "$do_session" = 1 ]; then
  mkdir -p "$work/session"
  : >"$work/session/list"
  for entry in "${session[@]}"; do
    IFS='|' read -r f word note <<<"$entry"
    [ -f "$f" ] || { echo "session: $f missing, skipped"; continue; }
    name="$(basename "$f" .pdf)"
    # Work on a copy, so the corpus file and an older -annotated.pdf stay out of it.
    cp "$f" "$work/session/$name.pdf"
    rm -f "$work/session/$name-annotated.pdf"
    echo "session: $name"
    run_one session "$work/session/$name.pdf" "$work/session/$name.log" "$word" "$note"
    saved="$work/session/$name-annotated.pdf"
    {
      if [ -f "$saved" ]; then
        if command -v qpdf >/dev/null; then
          if qpdf --check "$saved" >"$saved.qpdf" 2>&1; then echo -e "qpdf\tok"
          else echo -e "qpdf\tFAIL $(tail -n 2 "$saved.qpdf" | tr '\n' ' ')"; fi
        else echo -e "qpdf\tskipped (no qpdf)"; fi
        osz=$(stat -c %s "$work/session/$name.pdf")
        if cmp -s -n "$osz" "$work/session/$name.pdf" "$saved"; then echo -e "prefix\tok"
        else echo -e "prefix\tFAIL"; fi
        echo -e "saved_bytes\t$(stat -c %s "$saved") (original $osz)"
        if [ -n "$pdfjs" ]; then
          if command -v "${NODE:-node}" >/dev/null && [ -f "$pdfjs/legacy/build/pdf.mjs" ]; then
            if "${NODE:-node}" "$here/pdfjs-annots.mjs" "$pdfjs" "$saved" >"$saved.pdfjs" 2>"$saved.pdfjs.err"; then
              echo -e "pdfjs\t$(python3 -I "$work/pdfjs-check.py" "$work/session/$name.log" "$saved.pdfjs")"
            else echo -e "pdfjs\tFAIL node: $(tail -n 1 "$saved.pdfjs.err")"; fi
          else echo -e "pdfjs\tskipped (no node or no pdfjs-dist in $pdfjs)"; fi
        fi
      else
        echo -e "saved_file\tnone"
      fi
    } >"$work/session/$name.post"
    printf '%s\t%s\n' "$name" "$f" >>"$work/session/list"
  done
fi

python3 -I - "$work" "$commit" "$json" "$timeout_s" <<'PY'
import json, os, statistics, sys

work, commit, json_out, timeout_s = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
HANG_MS = 5000.0


def records(path):
    out = []
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                out.append(line.rstrip("\n").split("\t"))
    except FileNotFoundError:
        pass
    return out


def meta(path):
    return {r[0]: r[1] for r in records(path) if len(r) >= 2}


def pct(xs, q):
    if not xs:
        return None
    xs = sorted(xs)
    k = max(0, min(len(xs) - 1, int(round(q * (len(xs) - 1)))))
    return xs[k]


def tcl_list(s):
    # The page lists the wrapper logs are plain words ("3", "e4").
    return s.split() if s else []


def parse_corpus(name, log):
    recs = records(log)
    m = meta(log + ".meta")
    r = {"file": name, "opened": False, "pages": 0, "pages_displayed": 0, "render_errors": [],
         "open_ms": None, "connect_ms": None, "page_ms": [], "wait_ms": [], "hangs": [],
         "max_event_ms": 0.0, "max_event": "", "peak_rss_mib": None, "viewer_rc": None,
         "driver_rc": None, "fatal": None, "status_open": "", "wall_s": None, "nav_mismatch": []}
    first = {}      # page index -> (event ms, event)
    hwm = 0
    for rec in recs:
        k = rec[0]
        if k == "connect_ms":
            r["connect_ms"] = float(rec[1])
        elif k == "open_ms":
            r["open_ms"] = float(rec[1])
            r["status_open"] = rec[2] if len(rec) > 2 else ""
        elif k == "pages":
            r["pages"] = int(rec[1])
        elif k == "page":
            p = int(rec[1])
            w = float(rec[2])
            r["wait_ms"].append(w)
            if p > 1 and len(rec) > 3 and rec[3] != str(p):
                r["nav_mismatch"].append(p)
        elif k == "ev":
            dt = float(rec[1])
            new = tcl_list(rec[2])
            ev = rec[3] if len(rec) > 3 else ""
            # Task 8.8: pages shown by a `poll` event carry their time from request to display.
            tw = tcl_list(rec[4]) if len(rec) > 4 else []
            ttd = {int(tw[i]): float(tw[i + 1]) for i in range(0, len(tw) - 1, 2)}
            if dt > r["max_event_ms"]:
                r["max_event_ms"], r["max_event"] = dt, ev
            if dt > HANG_MS:
                r["hangs"].append({"event": ev, "ms": dt, "pages": new})
            for x in new:
                err = x.startswith("e")
                idx = int(x[1:] if err else x)
                if idx not in first:
                    first[idx] = (dt if err else ttd.get(idx, dt), ev, err)
        elif k == "hwm":
            hwm = max(hwm, int(rec[1]))
        elif k == "fatal":
            r["fatal"] = " ".join(rec[1:])
    st = r["status_open"]
    r["opened"] = r["pages"] > 0 and "cannot open" not in st and "cannot read" not in st
    # Page 1 is put on screen by the open event, which also parses the file: its own render
    # time is the one the status line reports.
    import re
    mt = re.search(r"rendered in ([0-9.]+) ms", st)
    for idx, (dt, ev, err) in sorted(first.items()):
        if idx == 0 and mt and ev.startswith("open"):
            dt = float(mt.group(1))
        r["page_ms"].append({"page": idx + 1, "ms": dt, "event": ev.split(" ")[0], "error": err})
        if err:
            r["render_errors"].append(idx + 1)
    r["pages_displayed"] = len(first)
    r["peak_rss_mib"] = round(hwm / 1024, 1) if hwm else None
    r["viewer_rc"] = int(m.get("viewer_rc", "-1"))
    r["driver_rc"] = int(m.get("driver_rc", "-1"))
    r["wall_s"] = float(m["wall_s"]) if "wall_s" in m else None
    try:
        err = open(log + ".stderr", encoding="utf-8", errors="replace").read().strip()
    except FileNotFoundError:
        err = ""
    try:
        err += open(log + ".stderr.note").read().strip()
    except FileNotFoundError:
        pass
    r["stderr"] = err[:2000]
    r["timed_out"] = r["driver_rc"] == 124 or r["driver_rc"] == 137
    r["crashed"] = (r["viewer_rc"] not in (0,)) or r["fatal"] is not None
    return r


result = {"commit": commit, "window": "1600x1000", "view": "continuous",
          "timeout_s": int(timeout_s), "hang_ms": HANG_MS, "files": [], "session": []}

lst = os.path.join(work, "corpus", "list")
for row in records(lst):
    if len(row) >= 1 and row[0]:
        result["files"].append(parse_corpus(row[0], os.path.join(work, "corpus", row[0] + ".log")))

slst = os.path.join(work, "session", "list")
for row in records(slst):
    if not row or not row[0]:
        continue
    name = row[0]
    base = os.path.join(work, "session", name)
    steps, events, hwm, res = [], [], 0, "FAIL"
    for rec in records(base + ".log"):
        if rec[0] == "step":
            steps.append({"step": rec[1], "result": rec[2], "detail": rec[3] if len(rec) > 3 else ""})
        elif rec[0] == "ev":
            events.append(float(rec[1]))
        elif rec[0] == "hwm":
            hwm = max(hwm, int(rec[1]))
        elif rec[0] == "result":
            res = rec[1]
        elif rec[0] == "fatal":
            steps.append({"step": "fatal", "result": "FAIL", "detail": " ".join(rec[1:])})
    post = {r[0]: r[1] for r in records(base + ".post") if len(r) >= 2}
    m = meta(base + ".log.meta")
    ok = res == "ok" and all(v.startswith("ok") or v.startswith("skipped") or k == "saved_bytes"
                             or (k == "saved_file") for k, v in post.items())
    ok = ok and m.get("viewer_rc") == "0"
    result["session"].append({"file": name, "result": "ok" if ok else "FAIL", "steps": steps,
                              "post": post, "viewer_rc": m.get("viewer_rc"),
                              "max_event_ms": max(events) if events else None,
                              "peak_rss_mib": round(hwm / 1024, 1) if hwm else None})

# Task 17.4b: every viewer-test run reports its capability monitor at exit (`refusals N forged
# refused`, `Viewer.Smoke.refusalReport`): no refusal, and a forged grant refused.
mon_logs = [os.path.join(work, "corpus", f["file"] + ".log.refusals") for f in result["files"]] + \
    [os.path.join(work, "session", s["file"] + ".log.refusals") for s in result["session"]]
mon_lines = []
for path in mon_logs:
    try:
        mon_lines += [l for l in open(path, encoding="utf-8").read().splitlines() if l]
    except FileNotFoundError:
        pass

files = result["files"]
all_ms = [p["ms"] for f in files for p in f["page_ms"]]
waits = [w for f in files for w in f["wait_ms"] if w >= 0]
opens = [f["open_ms"] for f in files if f["open_ms"] is not None]
summ = {
    "files": len(files),
    "files_opened": sum(1 for f in files if f["opened"]),
    "pages": sum(f["pages"] for f in files),
    "pages_displayed": sum(f["pages_displayed"] for f in files),
    "render_errors": sum(len(f["render_errors"]) for f in files),
    "ttd_median_ms": statistics.median(all_ms) if all_ms else None,
    "ttd_p95_ms": pct(all_ms, 0.95),
    "ttd_max_ms": max(all_ms) if all_ms else None,
    "pages_over_500ms": sum(1 for x in all_ms if x > 500),
    "wait_median_ms": statistics.median(waits) if waits else None,
    "wait_p95_ms": pct(waits, 0.95),
    "wait_max_ms": max(waits) if waits else None,
    "open_median_ms": statistics.median(opens) if opens else None,
    "open_max_ms": max(opens) if opens else None,
    "hangs": sum(len(f["hangs"]) for f in files),
    "crashes": sum(1 for f in files if f["crashed"]),
    "timeouts": sum(1 for f in files if f["timed_out"]),
    "peak_rss_mib_max": max((f["peak_rss_mib"] or 0) for f in files) if files else None,
    "peak_rss_mib_median": statistics.median([f["peak_rss_mib"] or 0 for f in files]) if files else None,
    "session_ok": sum(1 for s in result["session"] if s["result"] == "ok"),
    "session_runs": len(result["session"]),
    "monitor_reports": len(mon_lines),
    "monitor_refusals": sum(1 for l in mon_lines if not l.startswith("refusals 0 forged refused ")),
}
thr = {"all_open": summ["files_opened"] == summ["files"],
       "all_displayed": summ["pages_displayed"] == summ["pages"],
       "no_crash": summ["crashes"] == 0 and summ["timeouts"] == 0,
       "no_hang": summ["hangs"] == 0 and (summ["ttd_max_ms"] or 0) <= HANG_MS,
       "p95_le_500ms": (summ["ttd_p95_ms"] or 0) <= 500,
       "rss_le_1gib": (summ["peak_rss_mib_max"] or 0) <= 1024,
       "session": summ["session_ok"] == summ["session_runs"],
       "zero_refusals": summ["monitor_refusals"] == 0 and
           summ["monitor_reports"] == len(mon_logs)}
result["summary"] = summ
result["thresholds"] = thr
result["m8"] = all(thr.values())


def f1(x):
    return "-" if x is None else f"{x:.0f}" if isinstance(x, float) else str(x)


if files:
    print()
    print(f"{'file':34} {'pages':>5} {'shown':>5} {'open':>7} {'median':>7} {'p95':>7} {'max':>7} "
          f"{'>5s':>3} {'rss':>6} {'rc':>3}  notes")
    for f in files:
        ms = [p["ms"] for p in f["page_ms"]]
        notes = []
        if not f["opened"]:
            notes.append("NOT OPENED: " + f["status_open"][:80])
        if f["render_errors"]:
            notes.append(f"render errors on {f['render_errors'][:8]}")
        if f["fatal"]:
            notes.append("fatal: " + f["fatal"][:80])
        if f["timed_out"]:
            notes.append("TIMEOUT")
        if f["nav_mismatch"]:
            notes.append(f"nav mismatch {f['nav_mismatch'][:5]}")
        if f["stderr"]:
            notes.append("stderr: " + f["stderr"].splitlines()[0][:60])
        print(f"{f['file'][:34]:34} {f['pages']:>5} {f['pages_displayed']:>5} {f1(f['open_ms']):>7} "
              f"{f1(statistics.median(ms) if ms else None):>7} {f1(pct(ms, 0.95)):>7} "
              f"{f1(max(ms) if ms else None):>7} {len(f['hangs']):>3} {f1(f['peak_rss_mib']):>6} "
              f"{f['viewer_rc']:>3}  {'; '.join(notes)}")
for s in result["session"]:
    print()
    print(f"session {s['file']}: {s['result']} (viewer exit {s['viewer_rc']}, "
          f"max event {f1(s['max_event_ms'])} ms, peak RSS {f1(s['peak_rss_mib'])} MiB)")
    for st in s["steps"]:
        print(f"  {st['step']:14} {st['result']:4} {st['detail'][:150]}")
    for k, v in s["post"].items():
        print(f"  {k:14} {v}")
print()
print(f"commit {commit}; window 1600x1000, continuous; times in ms")
print("summary: " + ", ".join(f"{k} {f1(v) if not isinstance(v, float) else f'{v:.1f}'}"
                              for k, v in summ.items()))
print("thresholds: " + ", ".join(f"{k} {'yes' if v else 'NO'}" for k, v in thr.items()))
print(f"M8 (docs/viewer-corpus.md thresholds): {'holds' if result['m8'] else 'does NOT hold'}")
if json_out:
    with open(json_out, "w", encoding="utf-8") as f:
        json.dump(result, f, indent=1, ensure_ascii=False)
        f.write("\n")
sys.exit(0 if result["m8"] else 1)
PY
