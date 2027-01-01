---
name: Offline Linux Verifier
overview: Package a relocatable Linux x86_64 offline verification environment from the existing WSL Lean 4.34.0-rc2 toolchain and pinned Mathlib/Lake packages (no SST math source changes), then prove reconstruction with `certify.py --offline` under network isolation.
todos:
  - id: pack-scripts
    content: Add scripts/offline_linux packers + verify_offline.sh (no SST math edits)
    status: pending
  - id: build-archives
    content: Build toolchain + Mathlib packages + verifier archives under /home/mr/SST-Lean_Offline_Linux/
    status: pending
  - id: metadata
    content: Write ENVIRONMENT.json, SHA256SUMS, REPRODUCE.md, SIZE_REPORT.json, fingerprints
    status: pending
  - id: offline-test
    content: Run clean-dir offline reconstruction with network isolation; record real logs/exit codes
    status: pending
  - id: final-report
    content: Report exact sizes, SHA-256s, peak RSS, and PASS/FAIL from executed test only
    status: pending
isProject: false
---

# Portable Linux Offline Kernel Verification Package

## Inventory findings (gate before multi-GB archives)

Pins match accepted **v0.3.1-RC6.4** SOURCE ([`CURRENT_RELEASE.json`](Releases/v0.3.1/CURRENT_RELEASE.json), [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)):

| Component | Observed |
|---|---|
| Lean pin | `leanprover/lean4:v4.34.0-rc2` |
| Lean binary | `4.34.0-rc2`, `x86_64-unknown-linux-gnu`, commit `6a10ac8c…` |
| Mathlib | `85e3a25e006c35636f0e53b0e9296caca2685bc0` (detached HEAD) |
| Lake | `5.0.0-src+6a10ac8` (bundled in toolchain `bin/lake`) |
| Host | WSL2 Ubuntu, glibc **2.39**, arch **x86_64** |
| Python | 3.12.3; release dep `numpy==2.5.3` |

**Where things actually live**

- **Linux toolchain (usable):** `/home/mr/.local/share/sst-lean-rc631/lean-4.34.0-rc2-linux` — ELF Linux binaries (`lean`, `lake`, `leanchecker`, …). Uncompressed **~2.9 GB** (mostly `lib/lean`). Existing `lean.tar.zst` **554 MB**.
- **Linux Elan:** **not installed** in WSL (`~/.elan` absent). Windows Elan at `/mnt/c/Users/oscar/.elan` is **Windows-only** and must not be packaged.
- **Pinned deps + Linux oleans:** `/home/mr/.local/share/sst-lean-rc631/bootstrap/.lake/packages` — **~3.8 GB** total (mathlib **~3.1 GB** incl. **~2.5 GB** `.lake/build`; other Lake deps ~0.7 GB). Package `.git` trees total **~620 MB** (mathlib `.git` ~575 MB).
- **Mathlib `.ltar` download cache:** `/home/mr/.cache/mathlib` — only **~180 MB**; **not sufficient alone** for offline `lake build` without network/`--bootstrap`.
- **Project Windows `.lake`:** on `/mnt/c/workspace/projects/SST-Lean` — includes Windows artifacts (`cache.exe`); **do not** substitute for Linux packages/oleans.
- **SST project build:** absent in the Linux bootstrap tree (good — toolchain archive must exclude it).
- **Prior Linux peak RSS:** **~6.0 GiB** (`peak_rss_kib: 6271700` in [`Experiments/RC6.3.1/linux-register-audit/EXECUTION.json`](Releases/v0.3.1/Experiments/RC6.3.1/linux-register-audit/EXECUTION.json)); wall ~2.5–3 min for build+kernel on warm cache.

**Compressed size estimates (before creating archives)**

| Deliverable | Uncompressed | Est. compressed |
|---|---:|---:|
| `SST-Lean_Linux_Toolchain_v4.34.0-rc2.tar.gz` | ~2.9 GB | **~0.55–0.70 GB** (zst already 554 MB) |
| `SST-Lean_Mathlib_Offline_Cache_85e3a25e.tar.gz` | ~3.8 GB packages | **~1.3–1.7 GB** gzip |
| `SST-Lean_Offline_Verifier.zip` | scripts + metadata + reqs | **~few MB** |
| **Reviewer download total** | | **~2.0–2.4 GB** |
| Extract + SST build workspace | | **~10–12 GB** free disk |

Disk: WSL `/home` has **~921 GB free**; Windows `C:` only **~78 GB free** (96% used). **Build and store archives on the WSL filesystem**, not Desktop/`C:`.

`certify.py` offline contract (do not change math; wrapper only):

- Args: `--offline`, `--report`, `--evidence-dir`; **`--bootstrap` forbidden with `--offline`**.
- `--offline` skips remote Canon content fetch only; Lean build, kernel replay, axiom/registry audits, and Python regressions still run.
- `check_toolchain` requires Mathlib `git rev-parse HEAD` == pin and `git diff --quiet` — packages archive must keep valid git checkouts.

RC6.4 still records `offline_reconstruction: NOT_RUN` — this work produces a **separate** offline pack and evidence; it does not rewrite the accepted COMPLETE release.

```mermaid
flowchart LR
  src[SOURCE_zip]
  tc[Toolchain_tar_gz]
  deps[Mathlib_packages_tar_gz]
  ver[Offline_Verifier_zip]
  wrap[verify_offline.sh]
  cert[certify.py_offline]
  src --> wrap
  tc --> wrap
  deps --> wrap
  ver --> wrap
  wrap --> cert
```

## Chosen packaging approach

1. **Reuse** the proven Linux tree under `/home/mr/.local/share/sst-lean-rc631` (same pins as RC6.4). Do **not** copy Windows Elan/toolchains or Windows `.lake` oleans.
2. **Toolchain archive:** `tar` of `lean-4.34.0-rc2-linux/` preserving modes/symlinks; no project `.lake/build`; include LICENSE/LICENSES.
3. **Dependency archive:** full `.lake/packages/` at locked revs **including Linux compiled artifacts** (required for offline without `--bootstrap`). Keep real `.git` so `check_toolchain` passes. Do **not** include SST `.lake/build`. Optional note: slim git would save ~0.6 GB raw / ~0.2 GB gz but risks pin checks — keep full git for first verified pack.
4. **Verifier zip:** relocatable scripts + `requirements-release.txt` + metadata templates; **no** credentials; **no** embedded SOURCE; **no** multi-GB blobs in git.
5. **Output root:** `/home/mr/SST-Lean_Offline_Linux/` (WSL). Small packaging scripts live in-repo under [`scripts/offline_linux/`](scripts/offline_linux/) only (not mathematical SST/).
6. **Do not touch** RC6.5 campaign sources, A008, Coupled Twist Closure, or any `SST/**/*.lean` theorem content.

## Implementation steps (after you approve this plan)

### A. Packaging scripts (repo, small)

Add under `scripts/offline_linux/`:

- `pack_toolchain.sh` — create toolchain `.tar.gz` from the Linux toolchain dir; write component SHA-256.
- `pack_mathlib_cache.sh` — create packages `.tar.gz` from bootstrap `.lake/packages`; fingerprint each package HEAD.
- `pack_verifier.sh` — zip wrapper + docs + `requirements-release.txt` + empty evidence placeholders structure.
- `verify_offline.sh` — main entry (also shipped inside the verifier zip).

### B. `verify_offline.sh` behavior

Inputs: path to clean SOURCE tree; paths (or sibling layout) to toolchain + packages archives/dirs.

Behavior:

1. Resolve portable `LEAN_SYSROOT` / prepend `bin` to `PATH` (no elan, no hardcoded `/home/mr`).
2. Verify toolchain fingerprint (`lean --version`, lake version) vs `ENVIRONMENT.json`.
3. Restore `.lake/packages` into SOURCE (copy or extract); refuse if pins mismatch.
4. Create local venv from host `python3` + `pip install -r requirements-release.txt` (or use pre-existing venv if fingerprint matches).
5. Run `python -B Verification/certify.py --offline --report … --evidence-dir …` under `/usr/bin/time -v` when available.
6. Record `EXECUTION.json`-style fields: exit codes, seconds, peak RSS, uname, glibc, arch, dependency commits, SOURCE SHA-256 before/after.
7. Preserve `kernel-replay.log`, axiom audit JSON, certificate.
8. Support optional network-off test via `unshare -n` when permitted.

### C. Metadata in verifier pack / pack root

- `ENVIRONMENT.json` — toolchain, mathlib commit, lake deps, arch, glibc requirement (≥2.2.5 observed; recommend Ubuntu 22.04+/glibc 2.35+), disk (~12 GB), peak memory (~6+ GiB).
- `SHA256SUMS.txt`, `SIZE_REPORT.json`, `REPRODUCE.md`, third-party license pointers from Lean `LICENSE`/`LICENSES`.
- Actual offline reconstruction log paths after the live test.

### D. Offline reconstruction test (required for PASS claim)

1. Clean dir under `/tmp` or `/home/mr/…/offline-test/` — **not** the RC6.5 worktree.
2. Extract RC6.4 SOURCE zip (`source_sha256` `cb02e354…`).
3. Extract toolchain + packages; run `verify_offline.sh`.
4. Prefer `unshare -n` (or equivalent) so no network fetch can rescue a miss.
5. Claim PASS only if certify exits 0 and kernel/axiom/registry/python gates pass; otherwise report FAIL with logs. Do not fabricate certification.

### E. Reporting

Publish exact archive byte sizes and SHA-256; keep packs **outside** COMPLETE/SOURCE release directories.

## Explicit non-goals

- No Mathlib/Lean version migration.
- No GitHub push.
- No update of accepted RC6.4 `offline_reconstruction` field unless a separate release packaging request says so.
- No inclusion of Windows executables as Linux substitutes.
