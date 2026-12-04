SafePDF for Linux (x86_64)
==========================

A PDF viewer and annotator whose parsing, decoding, text extraction and rendering core is
written and proved in Lean 4. Highlights and notes are saved into the PDF as an incremental
update: the original bytes stay unchanged at the start of the file.
Source: https://github.com/Beneficial-AI-Foundation/safe-pdf

Run
  ./safe-pdf FILE.pdf        the viewer (bundled Tcl/Tk 9; needs an X11 or XWayland display)
  bin/inspect FILE.pdf       the command-line inspector (no display needed; run it
                             without arguments for its usage)

Contents
  safe-pdf       launcher: sets the bundled Tcl/Tk paths and starts bin/viewer
  bin/viewer     the viewer
  bin/worker     the document worker: the viewer starts it per document, confined by a
                 seccomp allowlist with an empty environment; it receives document bytes only
  bin/inspect    the inspector
  lib/           Tcl/Tk 9.0.4 shared libraries and scripts
  LICENSE        SafePDF (MIT); LICENSE-tcl.txt and LICENSE-tk.txt for Tcl/Tk

Requirements
  glibc, libX11 and libXft (present on any desktop Linux). PDFs that use the standard 14
  fonts without embedding them need substitute fonts on the system: install the URW base-35
  fonts (Debian/Ubuntu: fonts-urw-base35) or TeX Gyre (fonts-texgyre). Without either, that
  text is not drawn; embedded fonts are unaffected.

Checking this download
  This archive was built and signed by VeriLib from the tagged commit, twice, with the same
  bytes both times. The release's verify page on VeriApps lists the commands to check the
  signature and checksum, and to rebuild it yourself.
