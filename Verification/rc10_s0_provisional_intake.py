"""RC10: provisional S0 intake amendments + OPO reconcile + queue updates. No commits."""
from __future__ import annotations

import json
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT / "Integration"


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text if text.endswith("\n") else text + "\n", encoding="utf-8", newline="\n")


def write_json(path: Path, obj) -> None:
    write(path, json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False))


def main() -> None:
    registry = json.loads((ROOT / "THEOREM_REGISTRY.json").read_text(encoding="utf-8"))
    proposed = json.loads(
        (INTEGRATION / "RC8_PROVENANCE_REGISTRY_PROPOSED.json").read_text(encoding="utf-8")
    )
    proposed["application_status"] = "PROPOSED_NOT_APPLIED"
    proposed["note"] = (
        "Do not mutate THEOREM_REGISTRY.json provenance fields from this proposal. "
        "Classifications remain provisional until Lean-level dependency audit underpins them."
    )
    proposed["issued_utc"] = utc_now()
    write_json(INTEGRATION / "RC8_PROVENANCE_REGISTRY_PROPOSED.json", proposed)

    # Collect all unresolved_obligations from registry (preserve all)
    reg_obs = []
    for t in registry["theorems"]:
        for i, o in enumerate(t.get("unresolved_obligations") or []):
            text = o if isinstance(o, str) else json.dumps(o, ensure_ascii=False)
            reg_obs.append(
                {
                    "source": "THEOREM_REGISTRY.json",
                    "theorem_id": t["id"],
                    "index": i,
                    "text": text,
                    "rc10_queue_id": None,
                }
            )

    recon = json.loads(
        (INTEGRATION / "THEOREM_REGISTRY_RECONCILIATION.json").read_text(encoding="utf-8")
    )
    recon_obs = []
    for row in recon.get("rows") or []:
        for i, o in enumerate(row.get("open_obligations") or []):
            recon_obs.append(
                {
                    "source": "THEOREM_REGISTRY_RECONCILIATION.json",
                    "theorem_id": row.get("live_registry_id") or row.get("historical_id"),
                    "historical_id": row.get("historical_id"),
                    "index": i,
                    "text": o,
                    "rc10_queue_id": None,
                }
            )

    # Existing OPO rows from RC8_OPEN_PROOF_OBLIGATIONS
    opo = json.loads((INTEGRATION / "RC8_OPEN_PROOF_OBLIGATIONS.json").read_text(encoding="utf-8"))
    opo_rows = opo.get("rows") or []

    reconciled = {
        "schema_version": 1,
        "issued_utc": utc_now(),
        "status": "PROVISIONAL_INTAKE",
        "policy": {
            "proposed_registry": "PROPOSED_NOT_APPLIED",
            "unknown_provenance_blocks_target_independent_physical_claims": True,
            "unknown_provenance_does_not_block_pure_math_with_symbolic_parameters": True,
            "T059": "conditional_target_dependent_amplitude_relation_not_independent_alpha",
            "lean_level_dependency_audit": "REQUIRED_FOR_REGISTRY_ONLY_PARALLEL_NOT_GLOBAL_BLOCKER",
        },
        "counts": {
            "registry_unresolved_obligation_texts": len(reg_obs),
            "reconciliation_open_obligations": len(recon_obs),
            "opo_file_rows": len(opo_rows),
        },
        "registry_unresolved_obligations": reg_obs,
        "reconciliation_open_obligations": recon_obs,
        "opo_rows_preserved": opo_rows,
        "constant_classes": {
            "physically_undetermined_symbolic": [
                "Gamma",
                "R0",
                "b",
                "profile shape within class",
                "reference density rho0 when used as hypothesis",
            ],
            "electron_calibrated": [
                "v_*=alpha*c/2",
                "r_c=alpha*hbar/(2*m_e*c)",
                "horn reconstruction calibrated to m_e",
            ],
            "exact_definitions": [
                "biotSavartVelocity integral definition",
                "kineticEnergy := (1/2) integral ||u||^2",
                "Helicity.total",
            ],
            "external_measurements": [
                "measured electron mass",
                "CODATA alpha",
                "QED anomaly benchmark comparator",
            ],
        },
        "T059_note": (
            "Treat as conditional, target-dependent amplitude relation under b^2=(9/5)x and "
            "QED comparator exposure. Do not claim independent alpha or anomaly derivation."
        ),
        "OPO_014_policy": (
            "Unknown provenance blocks target-independent physical claims. "
            "It does not block pure mathematical proofs that treat scales as symbolic parameters."
        ),
    }
    write_json(INTEGRATION / "RC10_OPO_RECONCILED.json", reconciled)

    # Update proof obligation queue
    queue = json.loads(
        (INTEGRATION / "RC10_PROOF_OBLIGATION_QUEUE.json").read_text(encoding="utf-8")
    )
    items = queue.get("items") or []
    existing_ids = {it["id"] for it in items}

    extras = [
        {
            "id": "PO-S2-T056-WIDTH",
            "story": "S2",
            "title": "T056 explicit positive safe width for rotated-normal push-offs",
            "hypotheses": ["coprime p,q", "R0>0", "0<b<1"],
            "prerequisites": ["SST_T056"],
            "acceptance": ["KERNEL_VERIFIED or PARTIAL"],
            "status": "READY",
            "evidence_paths": ["SST/FiniteCore/TorusNativeLinking.lean"],
            "next_step": "Prove uniform width / chord control",
            "priority": 81,
            "blocks": ["PO-S3-H-GEN"],
            "source_obligation": recon_obs[0]["text"] if recon_obs else None,
        },
        {
            "id": "PO-S2-T056-MERIDIAN",
            "story": "S2",
            "title": "T056 oriented meridian linking +1",
            "hypotheses": ["justified width"],
            "prerequisites": ["PO-S2-T056-WIDTH"],
            "acceptance": ["KERNEL_VERIFIED or PARTIAL"],
            "status": "READY",
            "evidence_paths": ["SST/FiniteCore/TorusNativeLinking.lean"],
            "next_step": "Meridian linking / Gauss decomposition",
            "priority": 82,
            "blocks": ["PO-S3-H-GEN"],
        },
        {
            "id": "PO-S2-T056-SL",
            "story": "S2",
            "title": "T056 twisted ribbon self-linking m - p*q",
            "hypotheses": ["certified width"],
            "prerequisites": ["PO-S2-T056-WIDTH", "PO-S2-T056-MERIDIAN"],
            "acceptance": ["KERNEL_VERIFIED or PARTIAL"],
            "status": "READY",
            "evidence_paths": ["SST/FiniteCore/TorusNativeLinking.lean"],
            "next_step": "Deduce SL_m = m - pq",
            "priority": 83,
            "blocks": ["PO-S3-H-GEN"],
        },
        {
            "id": "PO-T014-KERNEL-REMAINDER",
            "story": "S2",
            "title": "T014 general near-diagonal / hLocal remainder estimate",
            "hypotheses": ["smooth ribbon hypotheses from T014"],
            "prerequisites": ["SST_T014"],
            "acceptance": ["KERNEL_VERIFIED or keep OPEN"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Locate T014 remainder obligation and attack or PARTIAL",
            "priority": 85,
            "blocks": [],
            "note": "Explicitly added per owner ACCEPT S0 provisional intake",
        },
        {
            "id": "PO-S1-KE-06",
            "story": "S1",
            "title": "Density scaling of kinetic energy",
            "hypotheses": ["Continuous compactly supported omega"],
            "prerequisites": ["PO-S1-KE-01", "kineticEnergy_smul"],
            "acceptance": ["KERNEL_VERIFIED density/amplitude scaling law"],
            "status": "READY",
            "evidence_paths": ["SST/FiniteCore/BiotSavartKineticEnergy.lean"],
            "next_step": "Relate to flux-normalized / smul forms already landed",
            "priority": 45,
            "blocks": [],
        },
        {
            "id": "PO-S1-KE-07",
            "story": "S1",
            "title": "Dimensionless energy functional",
            "hypotheses": ["symbolic Gamma, length scales"],
            "prerequisites": ["PO-S1-KE-02", "PO-S1-KE-03"],
            "acceptance": ["KERNEL_VERIFIED dimensionless form or PARTIAL"],
            "status": "READY",
            "evidence_paths": ["SST/FiniteCore/BiotSavartKineticEnergy.lean"],
            "next_step": "Normalize E by Gamma^2 / length",
            "priority": 46,
            "blocks": [],
        },
        {
            "id": "PO-S1-KE-08",
            "story": "S1",
            "title": "Winding-dependent energy (subsequent)",
            "hypotheses": ["RC8 helicity endpoints"],
            "prerequisites": ["PO-S1-KE-01", "PO-S3-H-T23"],
            "acceptance": ["KERNEL_VERIFIED relation/gap; no false E=H identity"],
            "status": "READY",
            "evidence_paths": ["SST/FiniteCore/BiotSavartKineticEnergy.lean"],
            "next_step": "Use kineticEnergy_ne_native_helicity / HelicityEnergyBounds",
            "priority": 56,
            "blocks": [],
        },
        {
            "id": "PO-PROV-LEAN-DEP",
            "story": "S0",
            "title": "Lean-level signature/dependency audit for REGISTRY_ONLY families",
            "hypotheses": [],
            "prerequisites": [],
            "acceptance": ["Declaration-dependency report; not global math blocker"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Parse .lean decls / imports vs registry; parallel to S1+",
            "priority": 15,
            "blocks": [],
            "note": "Unknown provenance does not block target-free symbolic math",
        },
    ]

    for e in extras:
        if e["id"] not in existing_ids:
            items.append(e)

    # Update S1 KE statuses for landed work
    for it in items:
        if it["id"] in {"PO-S1-KE-01", "PO-S1-KE-02"}:
            it["status"] = "IMPLEMENTED"
            it["evidence_paths"] = ["SST/FiniteCore/BiotSavartKineticEnergy.lean"]
            it["next_step"] = "KERNEL_VERIFIED after lake build confirmation"
        if it["id"] == "PO-S1-KE-03":
            it["status"] = "IMPLEMENTED"
            it["evidence_paths"] = ["SST/FiniteCore/BiotSavartKineticEnergy.lean"]
            it["title"] = "Homothety scaling (+ flux-normalized form)"
            it["next_step"] = "KERNEL_VERIFIED after lake build confirmation"
        if it["id"] == "PO-S1-KE-04":
            it["status"] = "IMPLEMENTED"
            it["evidence_paths"] = [
                "SST/FiniteCore/BiotSavartKineticEnergy.lean",
                "SST/Vorticity/HelicityEnergyBounds.lean",
            ]
            it["next_step"] = "Gap documented via kineticEnergy_ne_native_helicity"

    queue["items"] = items
    queue["issued_utc"] = utc_now()
    queue["s0_intake"] = "PROVISIONAL"
    write_json(INTEGRATION / "RC10_PROOF_OBLIGATION_QUEUE.json", queue)

    write(
        INTEGRATION / "RC10_S0_PROVISIONAL_INTAKE.md",
        f"""# RC10 S0 — Provisional provenance intake

**Issued:** {utc_now()}  
**Status:** PROVISIONAL_INTAKE (research intake, not provenance certification)

## Accepted

- Seven RC8 provenance audit deliverables checked against frozen RC8 registry (59 families).
- Matrix coverage confirmed.

## Binding amendments

1. `RC8_PROVENANCE_REGISTRY_PROPOSED.json` is **PROPOSED_NOT_APPLIED**.
2. Lean-level declaration dependency audit for REGISTRY_ONLY families is required in parallel
   (`PO-PROV-LEAN-DEP`); module imports alone are insufficient. This is **not** a global
   blocker for target-free symbolic mathematics.
3. All registry `unresolved_obligations` preserved in `RC10_OPO_RECONCILED.json`
   (count: {len(reg_obs)} texts).
4. T056 width / meridian / SL and T014 kernel remainder added to
   `RC10_PROOF_OBLIGATION_QUEUE.json`.
5. **OPO-014 policy:** unknown provenance blocks target-independent *physical* claims;
   it does **not** block pure math with symbolic parameters.
6. Constant classes recorded (symbolic / electron-calibrated / exact definitions / external).
7. **T059:** conditional, target-dependent amplitude relation — no independent α/anomaly claim.
8. RC8 mathematical baseline and historical audit files retained.

## RC10 naming

Proof execution continues under **RC10_EXECUTE**. RC9 remains CONTRACT_BASELINE_ONLY.
""",
    )

    # Decision log append
    log_path = INTEGRATION / "RC10_DECISION_LOG.json"
    log = json.loads(log_path.read_text(encoding="utf-8"))
    log.setdefault("entries", []).append(
        {
            "utc": utc_now(),
            "event": "S0_provisional_intake_accepted",
            "detail": "PROPOSED_NOT_APPLIED; OPO reconciled; T056/T014 queued; continue S1 Lean",
        }
    )
    write_json(log_path, log)

    # VALIDATION prepend if missing
    val = ROOT / "VALIDATION.md"
    text = val.read_text(encoding="utf-8")
    if "RC10 S0 · Provisional provenance intake" not in text:
        marker = "# SST-Lean validation\n"
        block = (
            "## RC10 S0 · Provisional provenance intake\n\n"
            "Audit accepted as research intake (not provenance certification). "
            "Proposed registry PROPOSED_NOT_APPLIED. OPO reconciled; T056/T014 queued. "
            "Unknown provenance does not block target-free symbolic math. "
            "S1 Lean kinetic-energy module under way.\n"
            "[Intake](Integration/RC10_S0_PROVISIONAL_INTAKE.md) · "
            "[OPO reconciled](Integration/RC10_OPO_RECONCILED.json).\n\n"
        )
        if text.startswith(marker):
            write(val, marker + "\n" + block + text[len(marker) :].lstrip("\n"))

    print("provisional intake written; registry_obs", len(reg_obs), "queue", len(items))


if __name__ == "__main__":
    main()
