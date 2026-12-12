#!/usr/bin/env python3
"""Export SST-Lean v0.3.1-RC2 candidate distribution archives + SHA manifests.

Produces (under Desktop by default, or --out-dir):
  SST-Lean_v0.3.1_SOURCE.zip
  SST-Lean_v0.3.1_CERTIFICATION_EVIDENCE.zip
  SST-Lean_v0.3.1_NUMERICAL_EVIDENCE.zip
plus *.SHA256SUMS.txt next to each zip.

Archives are labeled RC2 candidate artifacts when integrity is incomplete.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import zipfile
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

SOURCE_EXCLUDE_DIR_NAMES = {
    ".lake",
    "__pycache__",
    ".git",
    "node_modules",
    ".venv",
    "venv",
}
SOURCE_EXCLUDE_SUFFIXES = {".olean", ".ilean", ".c", ".o", ".obj", ".pyc", ".pyo"}
SOURCE_EXCLUDE_NAME_GLOBS = {
    "SST-Lean_v0.3.1_SOURCE.zip",
    "SST-Lean_v0.3.1_CERTIFICATION_EVIDENCE.zip",
    "SST-Lean_v0.3.1_NUMERICAL_EVIDENCE.zip",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def should_exclude_source(path: Path) -> bool:
    rel_parts = path.relative_to(ROOT).parts
    if any(p in SOURCE_EXCLUDE_DIR_NAMES for p in rel_parts):
        return True
    if path.name in SOURCE_EXCLUDE_NAME_GLOBS:
        return True
    if path.suffix.lower() in SOURCE_EXCLUDE_SUFFIXES:
        return True
    if path.suffix.lower() == ".zip" and "archive" in {p.lower() for p in rel_parts}:
        return True
    return False


def add_tree(zf: zipfile.ZipFile, base: Path, arc_prefix: str, predicate) -> list[dict]:
    entries = []
    for path in sorted(base.rglob("*")):
        if not path.is_file():
            continue
        if not predicate(path):
            continue
        rel = path.relative_to(base).as_posix()
        arcname = f"{arc_prefix}/{rel}" if arc_prefix else rel
        data = path.read_bytes()
        zf.writestr(arcname, data)
        entries.append({
            "path": arcname,
            "sha256": sha256_bytes(data),
            "bytes": len(data),
        })
    return entries


def write_sums(zip_path: Path, entries: list[dict], zip_sha: str) -> Path:
    lines = [f"{zip_sha}  {zip_path.name}", ""]
    for e in entries:
        lines.append(f"{e['sha256']}  {e['path']}")
    out = zip_path.with_suffix(zip_path.suffix + ".SHA256SUMS.txt")
    out.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path.home() / "Desktop" / "SST-Lean_v0.3.1-RC2_dist",
        help="Output directory for zips (default: Desktop/SST-Lean_v0.3.1-RC2_dist)",
    )
    parser.add_argument(
        "--candidate-label",
        default="RC2_CANDIDATE",
        help="Label recorded in manifests when integrity is incomplete",
    )
    args = parser.parse_args()
    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    stamp = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    meta = {
        "schema_version": 1,
        "library_version": "0.3.1-RC2",
        "exported_at_utc": stamp,
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "artifact_class": args.candidate_label,
        "repo_root": str(ROOT).replace("\\", "/"),
        "notes": [
            "SOURCE excludes .lake build artifacts, __pycache__, nested archive zips",
            "CERTIFICATION_EVIDENCE includes .lake/certification reports when present",
            "NUMERICAL_EVIDENCE includes Integration fixtures and campaign outputs",
            "Workbench A008 / Closure v0.1.2 were not modified",
        ],
    }

    # --- SOURCE ---
    source_zip = out_dir / "SST-Lean_v0.3.1_SOURCE.zip"
    with zipfile.ZipFile(source_zip, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        source_entries = add_tree(
            zf, ROOT, "SST-Lean_v0.3.1_SOURCE",
            lambda p: not should_exclude_source(p),
        )
        zf.writestr(
            "SST-Lean_v0.3.1_SOURCE/EXPORT_META.json",
            json.dumps(meta, indent=2) + "\n",
        )
    source_sha = sha256_file(source_zip)
    write_sums(source_zip, source_entries, source_sha)

    # --- CERTIFICATION EVIDENCE ---
    cert_zip = out_dir / "SST-Lean_v0.3.1_CERTIFICATION_EVIDENCE.zip"
    cert_roots = [
        ROOT / ".lake" / "certification",
        ROOT / "Integration" / "ReleaseAcceptance_v0.3.1.json",
        ROOT / "Integration" / "FormalIntegrityRemediationLedger.md",
        ROOT / "Integration" / "RouteBProofObligations.md",
        ROOT / "Integration" / "T011_T016_ProofReview_v0.3.1-rc2.md",
        ROOT / "Integration" / "WorkbenchReadOnlyBaseline_v0.3.1-rc2.json",
        ROOT / "VALIDATION.md",
        ROOT / "AXIOMS.md",
        ROOT / "THEOREM_REGISTRY.json",
    ]
    with zipfile.ZipFile(cert_zip, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        cert_entries: list[dict] = []
        for item in cert_roots:
            if item.is_dir():
                cert_entries.extend(
                    add_tree(zf, item, f"CERTIFICATION_EVIDENCE/{item.name}", lambda p: p.is_file())
                )
            elif item.is_file():
                data = item.read_bytes()
                arc = f"CERTIFICATION_EVIDENCE/{item.name}"
                zf.writestr(arc, data)
                cert_entries.append({"path": arc, "sha256": sha256_bytes(data), "bytes": len(data)})
        zf.writestr(
            "CERTIFICATION_EVIDENCE/EXPORT_META.json",
            json.dumps(meta, indent=2) + "\n",
        )
    cert_sha = sha256_file(cert_zip)
    write_sums(cert_zip, cert_entries, cert_sha)

    # --- NUMERICAL EVIDENCE ---
    num_zip = out_dir / "SST-Lean_v0.3.1_NUMERICAL_EVIDENCE.zip"
    num_items = [
        ROOT / "Integration" / "fixtures",
        ROOT / "Integration" / "P1_DiscreteTrefoilCampaign_v0.1.0-outputs",
        ROOT / "Integration" / "RubanT023GeometryCertificate.json",
        ROOT / "Integration" / "LegacyTrefoilSources.json",
        ROOT / "Integration" / "TwistedCorePressurePhase_v0.1.1",
    ]
    with zipfile.ZipFile(num_zip, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        num_entries: list[dict] = []
        for item in num_items:
            if item.is_dir():
                num_entries.extend(
                    add_tree(zf, item, f"NUMERICAL_EVIDENCE/{item.name}", lambda p: p.is_file())
                )
            elif item.is_file():
                data = item.read_bytes()
                arc = f"NUMERICAL_EVIDENCE/{item.name}"
                zf.writestr(arc, data)
                num_entries.append({"path": arc, "sha256": sha256_bytes(data), "bytes": len(data)})
        zf.writestr(
            "NUMERICAL_EVIDENCE/EXPORT_META.json",
            json.dumps(meta, indent=2) + "\n",
        )
    num_sha = sha256_file(num_zip)
    write_sums(num_zip, num_entries, num_sha)

    index = {
        **meta,
        "archives": {
            "SOURCE": {"path": str(source_zip).replace("\\", "/"), "sha256": source_sha, "files": len(source_entries)},
            "CERTIFICATION_EVIDENCE": {"path": str(cert_zip).replace("\\", "/"), "sha256": cert_sha, "files": len(cert_entries)},
            "NUMERICAL_EVIDENCE": {"path": str(num_zip).replace("\\", "/"), "sha256": num_sha, "files": len(num_entries)},
        },
        "expected_cert_reports": [
            ".lake/certification/v0.3.1-rc2-t001-t053.json",
            ".lake/certification/formal-integrity-v0.3.1.json",
        ],
    }
    index_path = out_dir / "SST-Lean_v0.3.1_DIST_INDEX.json"
    index_path.write_text(json.dumps(index, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(index["archives"], indent=2))
    print(f"wrote {index_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
