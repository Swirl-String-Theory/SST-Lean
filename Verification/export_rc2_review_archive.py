#!/usr/bin/env python3
"""Export a lean review share pack to .archive/v0.3.1-RC2-t001-t053.zip.

Includes the visible source tree and a slim .lake tree (certification + light
metadata). Excludes other .* folders and the heavy .lake/packages + .lake/build
trees.
"""
from __future__ import annotations

import hashlib
import json
import zipfile
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / ".archive"
OUT_ZIP = OUT_DIR / "v0.3.1-RC2-t001-t053.zip"
OUT_SHA = OUT_DIR / "v0.3.1-RC2-t001-t053.zip.sha256"

EXCLUDE_DIR_NAMES = {
    "__pycache__",
    "venv",
    "node_modules",
}
# Heavy Lake trees: Mathlib/deps checkout + compiled oleans.
LAKE_EXCLUDE_TOP = {
    "packages",
    "build",
}
EXCLUDE_SUFFIXES = {
    ".olean",
    ".ilean",
    ".c",
    ".o",
    ".obj",
    ".pyc",
    ".pyo",
    ".dll",
    ".exe",
    ".so",
    ".dylib",
}


def should_exclude(path: Path) -> bool:
    rel = path.relative_to(ROOT)
    parts = rel.parts

    # Slim .lake: keep everything except packages/ and build/.
    if parts and parts[0] == ".lake":
        if len(parts) >= 2 and parts[1] in LAKE_EXCLUDE_TOP:
            return True
        if path.suffix.lower() in EXCLUDE_SUFFIXES:
            return True
        return False

    # Exclude every other .* folder.
    if any(part.startswith(".") for part in parts):
        return True
    if any(p in EXCLUDE_DIR_NAMES for p in parts):
        return True
    if path.suffix.lower() in EXCLUDE_SUFFIXES:
        return True
    if path.suffix.lower() == ".zip":
        if path.resolve() == OUT_ZIP.resolve():
            return True
        if path.parent == ROOT and (
            path.name.startswith("SST-Lean") or path.name.lower().startswith("sst-lean")
        ):
            return True
        if path.name.endswith("-outputs.zip"):
            return True
    return False


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def add_bytes(zf: zipfile.ZipFile, arc: str, data: bytes, entries: list[dict]) -> None:
    zf.writestr(arc, data)
    entries.append({"path": arc, "bytes": len(data)})


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    if OUT_ZIP.exists():
        OUT_ZIP.unlink()

    entries: list[dict] = []
    lake_files = 0
    prefix = "SST-Lean_v0.3.1-RC2-t001-t053"
    with zipfile.ZipFile(OUT_ZIP, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for path in sorted(ROOT.rglob("*")):
            if not path.is_file():
                continue
            if should_exclude(path):
                continue
            rel = path.relative_to(ROOT).as_posix()
            add_bytes(zf, f"{prefix}/{rel}", path.read_bytes(), entries)
            if rel.startswith(".lake/"):
                lake_files += 1

        meta = {
            "schema_version": 1,
            "artifact": "v0.3.1-RC2-t001-t053",
            "library_version": "0.3.1-RC2",
            "purpose": "independent_review_share",
            "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
            "exported_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "includes": [
                "visible source tree",
                "slim .lake (certification, config, logs; no packages/build)",
                "Integration / Verification / registry / validation docs",
            ],
            "excludes": [
                ".lake/packages (~Mathlib deps, multi-GB)",
                ".lake/build (compiled oleans)",
                "other .* folders (.git, .github, .cursor, .archive, .tmp*, .idea, ...)",
                "compiled artifacts (.olean/.ilean/.c/.o/.obj/.pyc/...)",
                "root share zips and *-outputs.zip",
                "__pycache__ / venv / node_modules",
            ],
            "notes": [
                "No official prior release baseline; this is an RC2 review candidate share pack.",
                "Workbench A008 / Closure v0.1.2 were not modified and are not bundled from Workbench.",
            ],
            "lake_files": lake_files,
            "file_count": len(entries) + 1,
        }
        add_bytes(
            zf,
            f"{prefix}/EXPORT_META.json",
            (json.dumps(meta, indent=2) + "\n").encode("utf-8"),
            entries,
        )

    digest = sha256_file(OUT_ZIP)
    OUT_SHA.write_text(f"{digest}  {OUT_ZIP.name}\n", encoding="utf-8", newline="\n")
    size_mb = OUT_ZIP.stat().st_size / (1024 * 1024)
    print(f"wrote {OUT_ZIP.as_posix()}")
    print(f"size_mb={size_mb:.2f}")
    print(f"files={len(entries)}")
    print(f"lake_files={lake_files}")
    print(f"sha256={digest}")
    print(f"sha_file={OUT_SHA.as_posix()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
