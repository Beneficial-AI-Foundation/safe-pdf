# Releasing SafePDF through VeriLib

SafePDF's Linux release is built, checked and signed by **VeriLib**, not by GitHub. A tag
`v*` starts the workflow `.github/workflows/verilib-release.yml`, whose one job asks VeriLib to
release the tagged commit. VeriLib then:

1. re-clones exactly that commit and atomizes the Lean code (Lake, at the repository root);
2. certifies it: the proof check runs in VeriLib's probe container and is anchored on chain;
3. builds the archive from [`veriapps-build.toml`](../veriapps-build.toml) twice, offline,
   with inputs it pinned itself, and refuses if the two archives differ;
4. signs `SHA256SUMS` and publishes the files under stable links.

VeriApps lists the app and links VeriLib's files; it builds and hosts nothing. Only Linux
x86_64 is released this way: VeriLib has no macOS builder yet, so the native macOS app
(`macos/`) is not part of a release.

## What a release contains

`SafePDF-linux-x86_64.tar.gz`, with one top-level folder `SafePDF/`:

| Path | What |
|---|---|
| `safe-pdf` | launcher ([`packaging/linux/safe-pdf`](../packaging/linux/safe-pdf)): sets the bundled Tcl/Tk paths, runs `bin/viewer` |
| `bin/viewer`, `bin/worker`, `bin/inspect` | the viewer, the confined document worker (found next to the viewer), the inspector |
| `lib/` | Tcl/Tk 9.0.4, built from source in the recipe (shared libraries and script libraries) |
| `README.txt`, `LICENSE`, `LICENSE-tcl.txt`, `LICENSE-tk.txt` | [`packaging/linux/README.txt`](../packaging/linux/README.txt) and the licenses |

Fonts are not bundled (the URW base-35 fonts are AGPL-3.0 with a font exception; see
`SafePdf/Shell/Fonts.lean`): users install `fonts-urw-base35` or `fonts-texgyre` for PDFs
that use the standard 14 fonts without embedding them.

## The recipe

[`veriapps-build.toml`](../veriapps-build.toml) unpacks the `jpeg2000` Lake dependency and
builds Tcl and Tk 9.0.4, all from VeriLib's pinned source archives (Tcl/Tk: the same pins
LeanEdit uses), then runs
[`packaging/linux/build-release.sh`](../packaging/linux/build-release.sh), which:

1. points Lake at the pinned source of the one Lake dependency, `jpeg2000`
   ([jpeg2000-lean](https://github.com/Beneficial-AI-Foundation/jpeg2000-lean), unpacked from
   `/deps/jpeg2000/`), by writing `.lake/package-overrides.json` — Lake reads it on top of
   `lake-manifest.json`, so nothing is cloned and the build needs no network;
2. builds the default targets and `viewer` and `tests` with Lake, with `PKG_CONFIG_PATH`
   pointing at the bundled Tk;
3. runs `lake exe tests` (every suite) and `scripts/check-hygiene.sh` (no `sorry`, `partial`,
   `unsafe` in the verified directories; every audited theorem depends only on `propext`,
   `Classical.choice`, `Quot.sound`) — a failure stops the release;
4. stages `SafePDF/` and packs it deterministically from `SOURCE_DATE_EPOCH` (sorted names,
   owner 0, fixed mtime and modes, `gzip -n`).

VeriLib runs the steps in a Debian 12 builder (pinned by digest) with the listed packages from
its frozen snapshot, in `/src` (the commit), as the unprivileged user `builder`, with
`TZ=UTC`, `LC_ALL=C.UTF-8`, the Lean toolchain read-only at `/opt/lean` and each `[[source]]`
in `/deps/<name>/`. Nothing else is downloaded; the recipe holds no URLs.

## One-time setup

1. **VeriLib.** The repository must be registered on the VeriLib instance; note its
   repository id. Ask VeriLib to pin what the recipe needs if it is not pinned yet:
   - the Lean toolchain `leanprover/lean4:v4.36.0` (must match `lean-toolchain`);
   - the `jpeg2000` source archive: GitHub's archive of jpeg2000-lean at the revision in
     `lake-manifest.json`
     (`https://github.com/Beneficial-AI-Foundation/jpeg2000-lean/archive/<rev>.tar.gz`, saved
     as `jpeg2000-lean-<rev>.tar.gz`; its SHA-256 is in the recipe, and its files equal that
     commit's). **When `lake-manifest.json` moves to a new revision, update the `[[source]]`
     entry and the `tar` step in the recipe and ask VeriLib to pin the new archive**;
   - the Tcl/Tk 9.0.4 source archives (pinned for LeanEdit; the hashes in the recipe are those);
   - the Debian 12 packages `gcc`, `make`, `pkg-config`, `python3`, `libx11-dev`, `libxft-dev`.
2. **Certifier.** The account whose key is used must be allowed to certify Lean; otherwise
   the release still builds, but without a certificate (`certificate_error`).
3. **API key.** On VeriLib, account page → API keys: a new key named
   `github-ci-safe-pdf`, access ALL, with an expiry date. It is shown once.
4. **GitHub.** Store the key as a secret and the instance as variables:

   ```bash
   gh secret set VERILIB_API_KEY -R Beneficial-AI-Foundation/safe-pdf
   ```

   ```bash
   gh variable set VERILIB_URL -R Beneficial-AI-Foundation/safe-pdf --body https://verilib.org
   ```

   ```bash
   gh variable set VERILIB_REPO_ID -R Beneficial-AI-Foundation/safe-pdf --body <id>
   ```

   (Use the dev server's URL instead of `https://verilib.org` while trying the flow.)

## Try the build before tagging

Every VeriLib release publishes `rebuild.tar.gz` (the build engine plus a recipe). Unpack one,
copy `veriapps-build.toml` into `trust/submissions/safe-pdf/` with `repo` and `commit` added
under `[app]`, and run (Docker, Python 3.11+):

```bash
python3 trust/build/veriapps_build.py safe-pdf
```

It runs the same two builds and the same comparison as VeriLib.

## Releasing

```bash
git tag -a v0.1.0 -m "SafePDF 0.1.0"
```

```bash
git push origin v0.1.0
```

The version is the tag without its `v` (letters, digits, `. _ + -`). The workflow can also be
started by hand from the Actions tab; the version is then the first 12 characters of the
commit. The job turns green once VeriLib has accepted the release (about a minute); the
certificate and the build continue on VeriLib (about 10 minutes for the two builds). The status
is public:

```bash
curl -s -H 'X-Requested-With: XMLHttpRequest' "$VERILIB_URL/v2/repo/$VERILIB_REPO_ID/releases/latest" | jq '.data | {state, ready, cert: .certificate.status, build: .builds["linux-x86_64"].status, error: .builds["linux-x86_64"].error}'
```

## When something fails

| Symptom | Likely cause |
|---|---|
| CI: `VERILIB_URL, VERILIB_REPO_ID and VERILIB_API_KEY must be set` | a value from step 4 is missing (variables vs secrets) |
| CI: HTTP 401/403 | the key is wrong, expired or revoked |
| `atomize_failed` | Lake cannot build the commit: check `lakefile.lean` and `lean-toolchain` |
| build error `not in sources.toml` / `sha256 differs` | an input is not pinned on VeriLib, or the recipe's hash differs |
| build error `run 1 failed` | a step failed; `build.log` is published. No network, user `builder` |
| build error `not reproducible` | something in the archive depends on time, order or path |

## Open points

- **Reproducibility of the Lean executables** has not been tried yet: the first trial build
  (above) answers it.
- **`worker-confinement` in the builder.** The suite installs a seccomp filter and probes that
  file, network and process access fail. It should pass in an unprivileged container; if
  VeriLib's builder forbids `seccomp(2)` itself, the suite fails the release and needs a
  builder-specific skip.
- **macOS** needs a VeriLib macOS builder and Apple code signing; VeriApps shows it as
  "coming soon" until then.
