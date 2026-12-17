"""RC10 S0: RC8 provenance/circularity audit + fingerprint discrepancy report.

Does not modify Lean sources, release archives, or THEOREM_REGISTRY.json.
Writes Integration/ deliverables only.
"""
from __future__ import annotations

import csv
import hashlib
import json
import re
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT / "Integration"
RELEASE_RC8 = ROOT / "Releases" / "v0.3.1" / "RC8"
PLANS_RC10 = ROOT / ".cursor" / "plans" / "✅done" / "✅epic_rc10_electron_closure_proof"
TARGETS = [
    "alpha",
    "electron_mass",
    "elementary_charge",
    "gyromagnetic_g",
    "electron_anomaly",
    "bohr_radius",
    "classical_electron_radius",
    "compton_wavelength",
    "sst_core_radius",
    "swirl_speed",
    "core_density",
    "circulation_scale",
]

PRIORITY = {
    "SST_T007",
    "SST_T015",
    "SST_T024",
    "SST_T033",
    "SST_T036",
    "SST_T037",
    "SST_T054",
    "SST_T055",
    "SST_T056",
    "SST_T057",
    "SST_T058",
    "SST_T059",
}


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text if text.endswith("\n") else text + "\n", encoding="utf-8", newline="\n")


def write_json(path: Path, obj) -> None:
    write(path, json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_registry():
    return json.loads((ROOT / "THEOREM_REGISTRY.json").read_text(encoding="utf-8"))


def text_blob(t: dict) -> str:
    parts = [
        str(t.get("scope") or ""),
        " ".join(t.get("assumptions") or []),
        " ".join(str(x) for x in (t.get("unresolved_obligations") or [])),
        json.dumps(t.get("canon") or {}, ensure_ascii=False),
        json.dumps(t.get("provenance_scope") or {}, ensure_ascii=False),
    ]
    return "\n".join(parts).lower()


TARGET_PATTERNS = {
    "alpha": [r"\balpha\b", r"\bα\b", r"fine.?structure", r"fine_structure"],
    "electron_mass": [r"\bm_e\b", r"electron mass", r"measured electron"],
    "elementary_charge": [r"\belementary charge\b", r"\bcharge\b", r"\bQ\b"],
    "gyromagnetic_g": [r"\bg\s*=\s*", r"gyromagnet", r"\bg-factor\b", r"\bg ≈"],
    "electron_anomaly": [r"anomal", r"\ba_e\b", r"a_geom"],
    "bohr_radius": [r"bohr"],
    "classical_electron_radius": [r"classical electron", r"\br_e\b"],
    "compton_wavelength": [r"compton"],
    "sst_core_radius": [r"core radius", r"\br_c\b", r"horn radius", r"core speed"],
    "swirl_speed": [r"swirl", r"\bv_\*", r"v_\*"],
    "core_density": [r"density", r"rho"],
    "circulation_scale": [r"circulation", r"\bΓ\b", r"\\bGamma\\b", r"gamma"],
}


def detect_targets(blob: str) -> dict[str, str]:
    out = {}
    for target, pats in TARGET_PATTERNS.items():
        hit = any(re.search(p, blob, re.I) for p in pats)
        out[target] = "keyword_hit" if hit else "no_keyword_hit"
    return out


def propose_status(t: dict) -> tuple[str, str]:
    """Return (proposed_provenance, rationale). Conservative: no INDEPENDENT_VERIFIED without full chain."""
    tid = t["id"]
    live = t.get("provenance_independence") or "UNRESOLVED"
    blob = text_blob(t)
    formal = t.get("formal_proof_status")
    phys = t.get("physical_applicability")

    if tid in {"SST_T054", "SST_T055", "SST_T056", "SST_T057"}:
        return (
            "NOT_APPLICABLE",
            "Pure geometric/topological torus/ribbon identities; no electron target in assumptions. N/A justified for physical-target independence. Formal opens (esp. T056) remain mathematical obligations, not circularity.",
        )
    if tid == "SST_T008":
        return ("NOT_APPLICABLE", "Registry marks N/A; retain pending deeper alias audit — proposed unchanged.")
    if tid == "SST_T007":
        return (
            "TARGET_DEPENDENT",
            "Assumptions explicitly use v_*=αc/2 and r_c=αℏ/(2 m_e c) and recover measured electron mass in calibrated chain.",
        )
    if tid == "SST_T037":
        return (
            "TARGET_DEPENDENT",
            "Fine-structure / Route-B audit family; alpha treated as external calibration target; formal_proof_status UNRESOLVED.",
        )
    if tid == "SST_T059":
        return (
            "MIXED",
            "Geometric twist expansion is mathematical; QED benchmark comparison and b²=(9/5)x hypothesis introduce target/comparator exposure. Do not claim independent anomaly prediction.",
        )
    if tid == "SST_T058":
        return (
            "INDEPENDENT_CANDIDATE",
            "Classical moment algebra (g=1 no-go under proportional current) has no m_e/α fit in the statement. Physical EM/spin realization remains UNRESOLVED / PHYSICAL_UNRESOLVED.",
        )
    if tid == "SST_T015":
        return (
            "INDEPENDENT_CANDIDATE",
            "Biot–Savart A1–A7 and exact finite-core helicity are kinematic/topological under stated hypotheses; no electron-mass/α calibration in core statements. Physical electron identification CONDITIONAL/NOT_ASSESSED→candidate only.",
        )
    if tid == "SST_T036":
        return (
            "INDEPENDENT_CANDIDATE",
            "Ruban finite-core geometry/field certificate is geometric; seed/reference pins are research provenance, not electron-target fits. Physical promotion CONDITIONAL.",
        )
    if tid == "SST_T033":
        return (
            "UNRESOLVED",
            "Independent mass route vocabulary exists but INDEPENDENT_PROVENANCE_VERIFIED reserved while Γ/v/E inventory missing.",
        )
    if tid == "SST_T024":
        return (
            "UNRESOLVED",
            "Target-free y*=1/(2π) under Option B specialization; model-selection independence from known electron scales not fully evidenced → keep UNRESOLVED.",
        )
    if live == "UNRESOLVED":
        return ("UNRESOLVED", "Live registry UNRESOLVED; insufficient end-to-end independence evidence for upgrade.")
    if live == "MIXED":
        return ("MIXED", "Retain MIXED pending full multi-target chain audit.")
    if live == "NOT_ASSESSED":
        # Weak upgrade only for clearly pure-math sounding scopes without alpha/m_e keywords
        if phys == "NOT_APPLICABLE":
            return ("NOT_APPLICABLE", "Physical applicability N/A; propose N/A for target independence.")
        if ("alpha" not in blob) and ("m_e" not in blob) and ("electron mass" not in blob):
            return (
                "CONDITIONAL",
                "No explicit α/m_e keywords in registry text, but absence of path ≠ independence. Propose CONDITIONAL (hypotheses-bound) rather than INDEPENDENT_VERIFIED.",
            )
        return ("UNRESOLVED", "Keyword hits on physical quantities without complete independence chain.")
    return (live, "Carry forward live registry classification pending deeper module-level audit.")


def dependency_edge(kind: str, note: str) -> dict:
    return {"kind": kind, "note": note}


def build_multi_target(t: dict, proposed: str) -> dict:
    blob = text_blob(t)
    hits = detect_targets(blob)
    per_target = {}
    for target, hit in hits.items():
        if proposed == "NOT_APPLICABLE" and target in {
            "alpha",
            "electron_mass",
            "electron_anomaly",
            "gyromagnetic_g",
        }:
            per_target[target] = dependency_edge(
                "not_applicable",
                "Family classified geometric/N/A for this physical target.",
            )
            continue
        if hit == "no_keyword_hit":
            per_target[target] = dependency_edge(
                "unknown_provenance",
                "No registry-text keyword hit; not evidence of independence.",
            )
        else:
            # classify severity for priority families
            if t["id"] == "SST_T007" and target in {"alpha", "electron_mass", "swirl_speed", "sst_core_radius"}:
                per_target[target] = dependency_edge("direct", "Named in calibrated reconstruction assumptions.")
            elif t["id"] == "SST_T037" and target == "alpha":
                per_target[target] = dependency_edge("direct", "Alpha declared external calibration target.")
            elif t["id"] == "SST_T059" and target in {"alpha", "electron_anomaly"}:
                per_target[target] = dependency_edge(
                    "historical_calibration_or_comparator",
                    "QED benchmark / x=α/π amplitude law exposure.",
                )
            elif t["id"] in {"SST_T015", "SST_T036"} and target == "circulation_scale":
                per_target[target] = dependency_edge(
                    "indirect",
                    "Circulation Γ appears as mathematical parameter, not fitted electron mass.",
                )
            else:
                per_target[target] = dependency_edge(
                    "indirect_or_lexical",
                    "Keyword present in scope/assumptions; chain not fully resolved → not INDEPENDENT_VERIFIED.",
                )
    return per_target


def fingerprint_report() -> dict:
    idx = json.loads((RELEASE_RC8 / "EXPORT_INDEX.json").read_text(encoding="utf-8"))
    rec = json.loads((RELEASE_RC8 / "CHECKPOINT_B_RECEIPT.json").read_text(encoding="utf-8"))
    acc = json.loads((RELEASE_RC8 / "ACCEPTANCE.json").read_text(encoding="utf-8"))
    source_zip = RELEASE_RC8 / "SST-Lean_v0.3.1-RC8_SOURCE.zip"
    live_zip = sha256_file(source_zip) if source_zip.exists() else None
    return {
        "issued_utc": utc_now(),
        "release_dir": "Releases/v0.3.1/RC8",
        "live_source_zip_sha256": live_zip,
        "export_index_source_archive_sha256": idx["archives"]["SOURCE"]["sha256"],
        "export_index_source_content_fingerprint": idx.get("source_sha256"),
        "acceptance_source_archive_sha256": acc.get("source_archive_sha256"),
        "receipt_packaged_source_archive_sha256": rec.get("packaged_source_archive_sha256"),
        "receipt_source_archive_sha256": rec.get("source_archive_sha256"),
        "receipt_delta_archive_sha256": rec.get("delta_archive_sha256"),
        "checkpoint_b_source_fingerprint": rec.get("checkpoint_b_source_fingerprint"),
        "mathematical_fingerprint": rec.get("mathematical_fingerprint"),
        "zip_matches_export_index": live_zip == idx["archives"]["SOURCE"]["sha256"],
        "zip_matches_packaged": live_zip == rec.get("packaged_source_archive_sha256"),
        "discrepancy": {
            "status": "EXPLAINED_OPEN_FOR_EXPORTER",
            "summary": (
                "Two different SOURCE byte hashes appear in Checkpoint B receipt: "
                "source_archive_sha256=56e0899e… vs packaged_source_archive_sha256=09e8abcc…. "
                "The live Releases/v0.3.1/RC8/SST-Lean_v0.3.1-RC8_SOURCE.zip matches 09e8abcc… "
                "(EXPORT_INDEX, ACCEPTANCE, SHA256SUMS, packaged). The 56e0899e… hash is the "
                "pre-package/reconstructable SOURCE identity; delta_archive_sha256=c551a9e6… "
                "links the pair but the delta zip is not present in the allocated RC8 directory. "
                "Separately, exporter --verify-only remains OPEN because archive records lack "
                "manifest_sha256 (Integration/ROADMAP_PRESERVATION_AUDIT.md §6). "
                "Research SHA agreement with Checkpoint B component zips is PASS; do not invent exporter PASS."
            ),
            "impact_on_rc10": (
                "RC8 remains mathematical baseline for RC10. Before claiming new source-bound "
                "kernel certificates beyond RC8, either supply the missing delta archive to "
                "reconstruct 56e0→09e8 or pin proofs explicitly to packaged 09e8 / fingerprint 8ed26bc8."
            ),
        },
    }


def open_obligations(registry) -> dict:
    rows = []
    for t in registry["theorems"]:
        opens = t.get("unresolved_obligations") or []
        if opens or t.get("formal_proof_status") == "UNRESOLVED":
            rows.append(
                {
                    "id": t["id"],
                    "formal_proof_status": t.get("formal_proof_status"),
                    "provenance_independence": t.get("provenance_independence"),
                    "unresolved_obligations": opens,
                    "priority": t["id"] in PRIORITY,
                }
            )
    # add T056 opens from reconciliation if needed
    recon_path = INTEGRATION / "THEOREM_REGISTRY_RECONCILIATION.json"
    if recon_path.exists():
        recon = json.loads(recon_path.read_text(encoding="utf-8"))
        for r in recon.get("rows") or []:
            if r.get("open_obligations"):
                rows.append(
                    {
                        "id": r.get("live_registry_id") or r.get("historical_id"),
                        "source": "THEOREM_REGISTRY_RECONCILIATION.json",
                        "open_obligations": r["open_obligations"],
                        "priority": True,
                    }
                )
    return {
        "schema_version": 1,
        "issued_utc": utc_now(),
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "note": "Mathematical opens only; not G7–G9 empirical gates.",
        "rows": rows,
    }


def rc9_inventory() -> dict:
    files = sorted(p.name for p in INTEGRATION.glob("RC9_*"))
    matrix = {}
    mp = INTEGRATION / "THEOREM_TO_DERIVATION_MATRIX.json"
    if mp.exists():
        m = json.loads(mp.read_text(encoding="utf-8"))
        matrix = {
            "path": "Integration/THEOREM_TO_DERIVATION_MATRIX.json",
            "row_count": len(m.get("rows") or []),
            "ids": [r.get("id") for r in m.get("rows") or []],
        }
    return {
        "issued_utc": utc_now(),
        "status": "CONTRACT_BASELINE_ONLY",
        "completion_annotation": "CONTRACT_COMPLETE",
        "not_claimed": ["FORMAL_COMPLETE", "KERNEL_VERIFIED for T061-T080", "PHYSICAL validation"],
        "integration_artifacts": files,
        "matrix": matrix,
        "t054_t080": [f"T{i:03d}" for i in range(54, 81)],
        "d0_d9": [f"D{i}" for i in range(0, 10)],
        "tc00_tc10": [f"TC{i:02d}" for i in range(0, 11)],
        "l01_l11": [f"L{i:02d}" for i in range(1, 12)],
        "rc8_reconcile_notes": {
            "B1_B5_helicity": "RC8 Story 9 PROOF_DECLARED under SST_T015 — RC9 contracts must not claim this as missing Lean.",
            "Story10_numerical": "RC8 CPU numerical PASS — RC9 T062 reuse T015 remains valid.",
            "Checkpoint_B": "Allocated series package v0.3.1-RC8; CURRENT still v0.3.1-RC6.5.2.",
        },
    }


def build_audit(registry) -> tuple[list[dict], dict]:
    rows = []
    proposed_registry = {
        "schema_version": 1,
        "issued_utc": utc_now(),
        "policy": "PROPOSED only — does not mutate THEOREM_REGISTRY.json",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "entries": [],
    }
    graph = {
        "schema_version": 1,
        "issued_utc": utc_now(),
        "targets": TARGETS,
        "nodes": [],
        "edges": [],
    }

    for t in registry["theorems"]:
        proposed, rationale = propose_status(t)
        per_target = build_multi_target(t, proposed)
        row = {
            "id": t["id"],
            "formal_proof_status": t.get("formal_proof_status"),
            "physical_applicability": t.get("physical_applicability"),
            "live_provenance_independence": t.get("provenance_independence"),
            "proposed_provenance_independence": proposed,
            "empirical_status": t.get("empirical_status"),
            "priority": t["id"] in PRIORITY,
            "rationale": rationale,
            "declaration_count": len(t.get("declarations") or []),
            "scope_excerpt": (t.get("scope") or "")[:240],
            "multi_target": per_target,
        }
        rows.append(row)
        proposed_registry["entries"].append(
            {
                "id": t["id"],
                "live": t.get("provenance_independence"),
                "proposed": proposed,
                "rationale": rationale,
                "formal_proof_status": t.get("formal_proof_status"),
                "physical_applicability": t.get("physical_applicability"),
                "empirical_status": t.get("empirical_status"),
            }
        )
        graph["nodes"].append({"id": t["id"], "proposed": proposed})
        for target, edge in per_target.items():
            if edge["kind"] not in {"not_applicable", "unknown_provenance"}:
                graph["edges"].append(
                    {
                        "theorem": t["id"],
                        "target": target,
                        "dependency_kind": edge["kind"],
                        "note": edge["note"],
                    }
                )
    return rows, {"rows": rows, "proposed_registry": proposed_registry, "graph": graph}


def write_markdown_audit(rows: list[dict], fp: dict, inv: dict) -> None:
    prio = [r for r in rows if r["priority"]]
    lines = [
        "# RC8 Provenance Audit",
        "",
        f"**Issued:** {utc_now()}",
        "**Baseline:** SST-Lean `v0.3.1-RC8` (Checkpoint B series package)",
        "**Scientific status:** EXPLORATORY_NOT_CERTIFIED",
        "**RELEASE_QUALIFIED:** false",
        "**CURRENT_RELEASE:** unchanged (observed pointer remains `v0.3.1-RC6.5.2`)",
        "**G7–G9:** NOT_RUN / deferred to v0.4.0 — this audit is not a G7-PASS",
        "",
        "## Method",
        "",
        "Separate columns: Lean formal status, mathematical content, physical applicability,",
        "parameter provenance, target independence, empirical validation.",
        "`INDEPENDENT_VERIFIED` is **not** assigned anywhere in this proposed set:",
        "absence of a dependency path is insufficient.",
        "",
        "## SOURCE fingerprint discrepancy",
        "",
        fp["discrepancy"]["summary"],
        "",
        f"- Live SOURCE zip SHA-256: `{fp['live_source_zip_sha256']}`",
        f"- Packaged / EXPORT archive SHA-256: `{fp['receipt_packaged_source_archive_sha256']}`",
        f"- Receipt `source_archive_sha256` (pre-package): `{fp['receipt_source_archive_sha256']}`",
        f"- Delta SHA-256 (not in allocated dir): `{fp['receipt_delta_archive_sha256']}`",
        f"- Content fingerprint: `{fp['checkpoint_b_source_fingerprint']}`",
        f"- Mathematical fingerprint: `{fp['mathematical_fingerprint']}`",
        "",
        fp["discrepancy"]["impact_on_rc10"],
        "",
        "## Registry class counts (live)",
        "",
    ]
    from collections import Counter

    c = Counter(r["live_provenance_independence"] for r in rows)
    for k, v in sorted(c.items()):
        lines.append(f"- `{k}`: {v}")
    lines += ["", "## Priority families", ""]
    for r in prio:
        lines += [
            f"### {r['id']}",
            f"- Formal: `{r['formal_proof_status']}`",
            f"- Physical applicability: `{r['physical_applicability']}`",
            f"- Live provenance: `{r['live_provenance_independence']}`",
            f"- Proposed provenance: `{r['proposed_provenance_independence']}`",
            f"- Empirical: `{r['empirical_status']}`",
            f"- Rationale: {r['rationale']}",
            f"- Scope: {r['scope_excerpt']}",
            "",
        ]
    lines += [
        "## N/A justification (T008, T054–T057)",
        "",
        "T054–T057 are geometric torus/ribbon families without electron-target assumptions in the registry.",
        "Keeping `NOT_APPLICABLE` for physical-target independence is justified.",
        "T056 still has **mathematical** open obligations (width / meridian / SL_m) — those are proof gaps, not circularity.",
        "T008 retained as N/A pending deeper alias audit.",
        "",
        "## RC9 contract baseline",
        "",
        f"Status: `{inv['status']}` / completion annotation `{inv['completion_annotation']}`.",
        "Historical RC9 plans retained; do not claim missing Lean for RC8 B1–B5 / Story 10 / Checkpoint B results.",
        "",
        "## Electron Closure reuse (without calibrated electron data)",
        "",
        "| Result | Reuse for | Caveat |",
        "|---|---|---|",
        "| T015 Biot–Savart A1–A7 | EM kinematics, energy integrand | Not Euler stationarity; not electron model |",
        "| T015 exact helicity Γ²(m−6) | topological constraint / winding | T(2,3)-family; do not transfer to general (p,q) |",
        "| T036 Ruban field certificate | carrier geometry | Geometric, not dynamical Euler solution |",
        "| T054–T057 ITG geometry | twist / linking / gear symmetry prep | N/A physically; T056 opens remain |",
        "| T058 g=1 no-go + correction identity | magnetic moment algebra | Needs physical current realization |",
        "| T059 geometric anomaly coeffs | diagnostic only | MIXED; QED comparator exposure |",
        "| T007 calibrated mass chain | **do not reuse** as independent mass | TARGET_DEPENDENT |",
        "",
        "## Deliverables",
        "",
        "- `Integration/RC8_PROVENANCE_AUDIT.md` (this file)",
        "- `Integration/RC8_THEOREM_PROVENANCE_MATRIX.csv`",
        "- `Integration/RC8_PROVENANCE_REGISTRY_PROPOSED.json`",
        "- `Integration/RC8_MULTI_TARGET_DEPENDENCY_GRAPH.json`",
        "- `Integration/RC8_CIRCULARITY_FINDINGS.md`",
        "- `Integration/RC9_INDEPENDENT_DERIVATION_ROADMAP.md`",
        "- `Integration/RC8_OPEN_PROOF_OBLIGATIONS.json`",
        "- `Integration/RC8_SOURCE_FINGERPRINT_REPORT.json`",
        "- `Integration/RC9_CONTRACT_INVENTORY.json`",
    ]
    write(INTEGRATION / "RC8_PROVENANCE_AUDIT.md", "\n".join(lines))


def write_circularity(rows: list[dict]) -> None:
    findings = []
    for r in rows:
        if r["proposed_provenance_independence"] in {"TARGET_DEPENDENT", "CALIBRATED", "MIXED"}:
            findings.append(
                {
                    "id": r["id"],
                    "severity": "target_dependence_or_mixed",
                    "proposed": r["proposed_provenance_independence"],
                    "detail": r["rationale"],
                }
            )
        if r["id"] == "SST_T059":
            findings.append(
                {
                    "id": "SST_T059",
                    "severity": "comparator_exposure",
                    "detail": "QED benchmark and b²=(9/5)x hypothesis must not be read as independent α prediction.",
                }
            )
        if r["id"] == "SST_T007":
            findings.append(
                {
                    "id": "SST_T007",
                    "severity": "calibrated_reconstruction",
                    "detail": "Electron-calibrated v_*, r_c inputs recover m_e — circular if used as independent prediction.",
                }
            )
    text = [
        "# RC8 Circularity Findings",
        "",
        f"**Issued:** {utc_now()}",
        "",
        "Conditionality is not circularity. The findings below flag **target dependence**,",
        "**calibration**, or **comparator exposure** that would poison independent Electron Closure claims.",
        "",
    ]
    for f in findings:
        text += [
            f"## {f['id']} — {f['severity']}",
            f.get("detail") or f.get("proposed") or "",
            "",
        ]
    text += [
        "## Non-findings",
        "",
        "- T015/T036 kinematic proofs are not circular merely because Γ is a free scale.",
        "- T054–T057 geometric N/A families are not circular; T056 opens are proof gaps.",
        "- G5 `audit_execution=PASS` is not target-independence.",
        "",
    ]
    write(INTEGRATION / "RC8_CIRCULARITY_FINDINGS.md", "\n".join(text))


def write_roadmap() -> None:
    text = f"""# RC9 Independent Derivation Roadmap (executed under RC10)

**Issued:** {utc_now()}  
**Note:** Filename preserves the requested `RC9_*` roadmap deliverable. **Execution tranche is RC10** on frozen RC9 contracts + RC8 math baseline.

## Priority order (independent math first)

1. **E1 / RC10-S2:** General T(p,q) reach, ribbon width, self-linking `SL_m = m − pq` (close T056 opens).
2. **A1 / RC10-S1:** Kinetic energy finiteness + Γ-homogeneity for Biot–Savart finite-core fields (from T015 A5).
3. **Helicity generalisation / RC10-S3:** `H = Γ²(m − pq)` after S2; Poloidal Gear linkage to T057.
4. **C / RC10-S6:** Concrete `j_corr` + g−1 criterion from T058 — **no g≈2 fit**.
5. **B1 / RC10-S4:** Hydrodynamic angular/linear momentum finiteness; inertial-mass boost deferred until Euler/D readiness.
6. **D1 / RC10-S5:** Euler pressure test/obstruction + material twist transport — geometry ≠ stationarity.
7. **F / RC10-S8:** Anomaly coefficient independence — no α as input.
8. **Spin/action / RC10-S7:** Symplectic/action candidates — no automatic spin-1/2.
9. **Packaging / RC10-S9:** Formal certification evidence for RC10 proofs only; G7–G9 still deferred to v0.4.0.

## Explicit non-reuse

- Do not use T007 calibrated chain as independent mass.
- Do not transfer T(2,3) helicity certificates to general (p,q) without S2/S3.
- Do not treat T059 QED comparator agreement as independence.

## Status vocabulary for RC10 stories

CONTRACT_COMPLETE · DERIVATION_COMPLETE · IMPLEMENTED · KERNEL_VERIFIED · NUMERICAL_PASS · FORMAL_COMPLETE · PARTIAL · BLOCKED · PHYSICAL_UNRESOLVED · DEFERRED

A plan/contract/TODO is never `FORMAL_COMPLETE`.
"""
    write(INTEGRATION / "RC9_INDEPENDENT_DERIVATION_ROADMAP.md", text)


def write_csv(rows: list[dict]) -> None:
    path = INTEGRATION / "RC8_THEOREM_PROVENANCE_MATRIX.csv"
    fields = [
        "id",
        "formal_proof_status",
        "physical_applicability",
        "live_provenance_independence",
        "proposed_provenance_independence",
        "empirical_status",
        "priority",
        "rationale",
    ] + [f"target__{t}" for t in TARGETS]
    with path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        for r in rows:
            out = {k: r.get(k, "") for k in fields if not k.startswith("target__")}
            for t in TARGETS:
                edge = (r.get("multi_target") or {}).get(t) or {}
                out[f"target__{t}"] = edge.get("kind", "")
            out["priority"] = r.get("priority")
            out["rationale"] = r.get("rationale")
            w.writerow(out)


def main() -> None:
    registry = load_registry()
    rows, pack = build_audit(registry)
    fp = fingerprint_report()
    inv = rc9_inventory()
    opens = open_obligations(registry)

    write_markdown_audit(rows, fp, inv)
    write_csv(rows)
    write_json(INTEGRATION / "RC8_PROVENANCE_REGISTRY_PROPOSED.json", pack["proposed_registry"])
    write_json(INTEGRATION / "RC8_MULTI_TARGET_DEPENDENCY_GRAPH.json", pack["graph"])
    write_circularity(rows)
    write_roadmap()
    write_json(INTEGRATION / "RC8_OPEN_PROOF_OBLIGATIONS.json", opens)
    write_json(INTEGRATION / "RC8_SOURCE_FINGERPRINT_REPORT.json", fp)
    write_json(INTEGRATION / "RC9_CONTRACT_INVENTORY.json", inv)
    print("wrote RC8 provenance audit deliverables")
    print("discrepancy", fp["discrepancy"]["status"])
    print("proposed counts", end=" ")
    from collections import Counter

    print(dict(Counter(r["proposed_provenance_independence"] for r in rows)))


if __name__ == "__main__":
    main()
