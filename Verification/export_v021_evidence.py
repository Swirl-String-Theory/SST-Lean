#!/usr/bin/env python3
"""Export a machine-readable v0.2.1 evidence manifest (paths + SHA-256)."""
from __future__ import annotations

import hashlib
import json
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "Integration" / "PhaseA_v0.2.1_EvidenceManifest.json"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    report = ROOT / ".lake/certification/t034-t037-v0.2.1.json"
    files = [
        ROOT / "THEOREM_REGISTRY.json",
        ROOT / "lakefile.toml",
        ROOT / ".github/workflows/certification.yml",
        ROOT / "Integration/RubanT023GeometryCertificate.json",
        ROOT / "Integration/RouteBAlphaDependencies.json",
        ROOT / "Integration/RouteBAlphaRouteContract.json",
        ROOT / "Integration/FineStructureDependencies.json",
        ROOT / "Integration/GeometryComparisonCampaign_v0.2.1-plan.json",
        ROOT / "Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz",
        ROOT / "Integration/T035_RemainderBoundResearchSpec.md",
        ROOT / "Integration/PhaseB_T038_T039_ProofSpec.md",
    ]
    if report.is_file():
        files.insert(0, report)
    entries = []
    for path in files:
        if not path.is_file():
            entries.append({"path": str(path.relative_to(ROOT)).replace("\\", "/"), "status": "MISSING"})
            continue
        entries.append({
            "path": str(path.relative_to(ROOT)).replace("\\", "/"),
            "sha256": sha256(path),
            "bytes": path.stat().st_size,
        })
    bundle_dir = ROOT / ".lake/certification/v0.2.1-evidence"
    bundle_dir.mkdir(parents=True, exist_ok=True)
    for path in files:
        if path.is_file():
            shutil.copy2(path, bundle_dir / path.name)
    manifest = {
        "schema_version": 1,
        "library_version": "0.2.1",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "evidence_bundle_dir": str(bundle_dir.relative_to(ROOT)).replace("\\", "/"),
        "files": entries,
        "gates_not_run": ["G7", "G8", "G9"],
        "p1_v18_gate_preserved": "FAIL_NOT_ENOUGH_KNOTS",
    }
    OUT.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"wrote {OUT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
