"""Write RC10_EXECUTE + obligation queue/ledgers; update epic policy. No git commit."""
from __future__ import annotations

import json
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT / "Integration"
DECISIONS = INTEGRATION / "Decisions"
EPIC = ROOT / ".cursor" / "plans" / "✅done" / "✅epic_rc10_electron_closure_proof" / "✅epic.plan.md"
CHECKPOINTS = ROOT / ".lake" / "rc10-checkpoints"


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text if text.endswith("\n") else text + "\n", encoding="utf-8", newline="\n")


def write_json(path: Path, obj) -> None:
    write(path, json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False))


EXECUTE = {
    "schema_version": 1,
    "record_id": "RC10_EXECUTE",
    "decision_date": "2026-12-17",
    "authorization": "RC10_EXECUTE",
    "authorization_scope": "autonomous_proof_research_S0_S9",
    "mode": "autonomous_proof_research",
    "owner_approval": "APPROVED — RC10_EXECUTE S0–S9 AUTONOMOUS",
    "supersedes": "RC10_PLAN.json for Lean S1–S9 execution",
    "s0_verification": {
        "status": "VERIFIED",
        "required_artifacts_present": True,
        "fingerprint_report": "Integration/RC8_SOURCE_FINGERPRINT_REPORT.json",
        "note": "CONTRACT_COMPLETE alone insufficient; artifacts + live zip match checked",
    },
    "proof_bar": "lean_kernel_plus_reproducible_numerical",
    "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
    "release_qualified": False,
    "current_release_advance": False,
    "g7_g8_g9": "DEFERRED_TO_v0.4.0",
    "owner_reapproval_between_stories": False,
    "start_lean_immediately_after_policy_write": True,
    "git_policy": {
        "automatic_commits": False,
        "push": False,
        "missing_commit_permission_is_not_blocker": True,
        "checkpoint_receipts": ".lake/rc10-checkpoints/",
    },
    "scheduler": {
        "unit": "proof_obligation",
        "select": "highest_priority_executable_with_prereqs",
        "blocked_story_does_not_stop_epic": True,
        "s2_does_not_block_t23_energy_winding": True,
        "seed_order": [
            "PO-S1-KE-01",
            "PO-S1-KE-02",
            "PO-S1-KE-03",
            "PO-S1-KE-04",
            "PO-S1-KE-05",
            "PO-S4-MOM-01",
            "PO-S6-G-01",
            "PO-S2-SL-01",
            "PO-S3-H-T23",
            "PO-S3-H-GEN",
            "PO-S5-EU-01",
            "PO-S8-AN-01",
            "PO-S7-SP-01",
            "PO-S9-CERT-01",
        ],
    },
    "autonomous_decision_policy": {
        "lean_success": "register_endpoint_run_numeric_continue",
        "lean_fail": "analyze_try_alternate_mathlib_supporting_lemmas_split",
        "too_general": "restricted_variant_keep_original_obligation_PARTIAL",
        "counterexample": "FALSIFIED_analyze_impact",
        "numeric_fail": "diagnose_keep_failures_no_posthoc_threshold",
        "cpu_pass_gpu_missing": "CPU_PASS_GPU_NOT_RUN",
        "physical_prereq_missing": "conditional_theorem_PHYSICAL_UNRESOLVED",
        "target_dependent": "seek_independent_else_UNRESOLVED",
        "blocked_story": "block_dependents_only_continue_independents",
        "t056_fail": "keep_certified_T23",
        "new_theorem_id": "overlap_check_then_candidate_proposal_only",
        "certify_fail": "fix_and_retry_interim",
        "g7_g9_missing": "deferred_not_rc10_blocker",
    },
    "stop_only_for": [
        "Canon_or_canonical_constant_change",
        "new_physical_postulate_as_SST",
        "unauthorized_axioms",
        "destructive_edits_to_existing_proofs_or_historical_releases",
        "CURRENT_RELEASE_or_release_promotion",
        "unauthorized_commit_push_publish",
        "baseline_integrity_failure",
        "no_executable_authorized_obligations_remain",
    ],
    "excluded": [
        "sorry",
        "admit",
        "unauthorized_axioms",
        "automatic_commits",
        "push",
        "release_promotion",
        "CURRENT_RELEASE advance",
        "G7_G8_G9_PASS_invention",
        "unauthorized_theorem_id_allocation",
        "FORMAL_COMPLETE_without_kernel_endpoints",
    ],
    "amendments_binding": [
        "per_obligation_dependencies",
        "S2_does_not_block_T23_energy_winding",
        "S6_reuse_T058_no_duplicate",
        "S4_separate_linear_hydro_angular_moments",
        "interim_builds_kernel_registry_axiom_S9_final",
        "hashed_checkpoints_not_auto_commits",
    ],
}


def seed_queue() -> dict:
    items = [
        {
            "id": "PO-S1-KE-01",
            "story": "S1",
            "title": "Define kineticEnergy and prove nonnegativity",
            "hypotheses": ["Continuous compactly supported omega"],
            "prerequisites": ["SST_T015 integrable_norm_sq_biotSavartVelocity"],
            "acceptance": ["KERNEL_VERIFIED kineticEnergy_nonneg"],
            "status": "IN_PROGRESS",
            "evidence_paths": [],
            "next_step": "Land BiotSavartKineticEnergy.lean",
            "priority": 10,
            "blocks": [],
        },
        {
            "id": "PO-S1-KE-02",
            "story": "S1",
            "title": "Circulation homogeneity E(r ω)=r² E(ω)",
            "hypotheses": ["Continuous compactly supported omega"],
            "prerequisites": ["PO-S1-KE-01", "biotSavartVelocity_smul"],
            "acceptance": ["KERNEL_VERIFIED kineticEnergy_smul"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Prove from velocity smul",
            "priority": 20,
            "blocks": [],
        },
        {
            "id": "PO-S1-KE-03",
            "story": "S1",
            "title": "Homothety scaling of kinetic energy",
            "hypotheses": ["s>0", "Continuous compactly supported omega"],
            "prerequisites": ["PO-S1-KE-01", "biotSavartVelocity_homothety"],
            "acceptance": ["KERNEL_VERIFIED kineticEnergy_homothety"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Change-of-variables integral",
            "priority": 30,
            "blocks": [],
        },
        {
            "id": "PO-S1-KE-04",
            "story": "S1",
            "title": "Document helicity–energy non-identity gap (whole space)",
            "hypotheses": [],
            "prerequisites": ["PO-S1-KE-01"],
            "acceptance": ["Obligation recorded; no false identity"],
            "status": "READY",
            "evidence_paths": ["SST/Vorticity/HelicityEnergyBounds.lean"],
            "next_step": "Ledger gap + module docstring",
            "priority": 40,
            "blocks": [],
        },
        {
            "id": "PO-S1-KE-05",
            "story": "S1",
            "title": "CPU numerical kinetic-energy smoke (no m_e)",
            "hypotheses": ["RC8 numerical canon scales"],
            "prerequisites": ["PO-S1-KE-01"],
            "acceptance": ["NUMERICAL_PASS or documented NOT_RUN with reason"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Dedicated smoke or reuse Story 10 kinetic tail",
            "priority": 50,
            "blocks": [],
        },
        {
            "id": "PO-S3-H-T23",
            "story": "S3",
            "title": "T(2,3) energy/winding reuse of certified helicity Γ²(m−6)",
            "hypotheses": ["RC8 Story 9 hypotheses"],
            "prerequisites": ["SST_T015 helicity endpoints"],
            "acceptance": ["KERNEL_VERIFIED reuse citation; not blocked by S2"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Independent of S2 T(p,q) generalisation",
            "priority": 55,
            "blocks": [],
            "note": "S2 blockage must not block this obligation",
        },
        {
            "id": "PO-S4-MOM-01",
            "story": "S4",
            "title": "Separate integrability: linear P, hydrodynamic P_hd, angular J_hd",
            "hypotheses": ["A5 decay class"],
            "prerequisites": ["SST_T015 A5"],
            "acceptance": ["Three separate KERNEL_VERIFIED statements or explicit gaps"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Do not infer from kinetic energy alone",
            "priority": 60,
            "blocks": [],
        },
        {
            "id": "PO-S6-G-01",
            "story": "S6",
            "title": "New j_corr geometry beyond T058 criterion (reuse criterion)",
            "hypotheses": ["T058 moment hypotheses"],
            "prerequisites": ["SST_T058 currentCorrectionMoment_criterion"],
            "acceptance": ["New geometric construction; no duplicate of T058 algebra"],
            "status": "READY",
            "evidence_paths": ["SST/FiniteCore/CurrentMoment.lean"],
            "next_step": "Build on T058; do not re-prove g=1 no-go",
            "priority": 70,
            "blocks": [],
        },
        {
            "id": "PO-S2-SL-01",
            "story": "S2",
            "title": "T056 safe width / meridian / SL_m=m−pq",
            "hypotheses": ["coprime p,q", "reach ε"],
            "prerequisites": ["SST_T056 partial"],
            "acceptance": ["KERNEL_VERIFIED or PARTIAL with opens"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Attack opens; failure keeps T(2,3)",
            "priority": 80,
            "blocks": ["PO-S3-H-GEN"],
        },
        {
            "id": "PO-S3-H-GEN",
            "story": "S3",
            "title": "General H=Γ²(m−pq)",
            "hypotheses": ["PO-S2-SL-01"],
            "prerequisites": ["PO-S2-SL-01"],
            "acceptance": ["KERNEL_VERIFIED or BLOCKED pending S2"],
            "status": "BLOCKED",
            "evidence_paths": [],
            "next_step": "Wait for S2 or keep PARTIAL",
            "priority": 90,
            "blocks": [],
        },
        {
            "id": "PO-S5-EU-01",
            "story": "S5",
            "title": "Euler pressure candidate or obstruction",
            "hypotheses": ["time-independent lift"],
            "prerequisites": ["PO-S1-KE-01"],
            "acceptance": ["Construction or obstruction KERNEL_VERIFIED"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Beltrami/pressure test",
            "priority": 100,
            "blocks": [],
        },
        {
            "id": "PO-S8-AN-01",
            "story": "S8",
            "title": "Anomaly independence vs T059",
            "hypotheses": ["no experimental alpha input"],
            "prerequisites": ["SST_T059"],
            "acceptance": ["Independent law or retained UNRESOLVED"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "No alpha fit",
            "priority": 110,
            "blocks": [],
        },
        {
            "id": "PO-S7-SP-01",
            "story": "S7",
            "title": "Symplectic/spin structure",
            "hypotheses": [],
            "prerequisites": [],
            "acceptance": ["DEFERRED allowed without false FORMAL_COMPLETE"],
            "status": "READY",
            "evidence_paths": [],
            "next_step": "Likely DEFERRED",
            "priority": 120,
            "blocks": [],
        },
        {
            "id": "PO-S9-CERT-01",
            "story": "S9",
            "title": "Final combined G0–G6 certification pack",
            "hypotheses": [],
            "prerequisites": ["prior landed obligations"],
            "acceptance": ["Evidence pack; no RELEASE_QUALIFIED"],
            "status": "BLOCKED",
            "evidence_paths": [],
            "next_step": "After interim work",
            "priority": 1000,
            "blocks": [],
        },
    ]
    return {
        "schema_version": 1,
        "issued_utc": utc_now(),
        "unit": "proof_obligation",
        "items": items,
    }


def main() -> None:
    write_json(DECISIONS / "RC10_EXECUTE.json", EXECUTE)
    plan = json.loads((DECISIONS / "RC10_PLAN.json").read_text(encoding="utf-8"))
    plan["s1_to_s9_lean_implementation"] = "AUTHORIZED_BY_RC10_EXECUTE"
    plan["superseded_for_execution_by"] = "RC10_EXECUTE.json"
    write_json(DECISIONS / "RC10_PLAN.json", plan)

    readme = (DECISIONS / "README.md").read_text(encoding="utf-8")
    if "[RC10_EXECUTE.json](RC10_EXECUTE.json) | RC10 autonomous" not in readme:
        if "| [RC10_EXECUTE.json]" not in readme:
            readme = readme.replace(
                "| [RC10_PLAN.json]",
                "| [RC10_EXECUTE.json](RC10_EXECUTE.json) | RC10 autonomous proof research S0–S9; no inter-story owner gate; no auto-commits | AUTHORIZED (2026-12-17) |\n| [RC10_PLAN.json]",
            )
        readme = readme.replace(
            "AUTHORIZED for S0 audit + plans only (2026-12-17)",
            "Superseded for Lean execution by RC10_EXECUTE; S0 audit baseline retained",
        )
        write(DECISIONS / "README.md", readme)

    write_json(INTEGRATION / "RC10_PROOF_OBLIGATION_QUEUE.json", seed_queue())
    write_json(
        INTEGRATION / "RC10_DECISION_LOG.json",
        {
            "schema_version": 1,
            "issued_utc": utc_now(),
            "entries": [
                {
                    "utc": utc_now(),
                    "event": "RC10_EXECUTE_authorized",
                    "detail": "Autonomous proof research mode; start S1 immediately after policy write",
                },
                {
                    "utc": utc_now(),
                    "event": "S0_verified",
                    "detail": "Seven audit deliverables present; SOURCE zip matches packaged 09e8; discrepancy EXPLAINED_OPEN_FOR_EXPORTER",
                },
            ],
        },
    )
    write_json(
        INTEGRATION / "RC10_BLOCKER_LEDGER.json",
        {
            "schema_version": 1,
            "issued_utc": utc_now(),
            "blockers": [
                {
                    "id": "BLK-S3-H-GEN",
                    "obligation": "PO-S3-H-GEN",
                    "reason": "Depends on PO-S2-SL-01 general self-linking",
                    "attempted_alternatives": [],
                    "independent_work_continues": ["PO-S3-H-T23", "PO-S1-*", "PO-S4-*", "PO-S6-*"],
                }
            ],
        },
    )

    if EPIC.exists():
        text = EPIC.read_text(encoding="utf-8")
        if "RC10_EXECUTE — AUTONOMOUS" not in text:
            text += f"""

## AUTHORIZE RC10_EXECUTE — AUTONOMOUS PROOF RESEARCH MODE

**Authorized:** {utc_now()} via `Integration/Decisions/RC10_EXECUTE.json`.

Execute S0–S9 without repeated owner approval between stories. Maximize kernel-verified math.
Plans/contracts are never `FORMAL_COMPLETE`.

### Autonomous decision policy

See `RC10_EXECUTE.json` `autonomous_decision_policy`.

### Scheduler

Proof-obligation queue: `Integration/RC10_PROOF_OBLIGATION_QUEUE.json`.
S2 does **not** block T(2,3) energy/winding (`PO-S3-H-T23`).

### Stop only for

Canon/constants, new physical postulate, unauthorized axioms, destructive proof/release edits, CURRENT/release promotion, unauthorized commit/push/publish, baseline integrity failure, or no executable obligations remain.

### Git

No automatic commits/pushes. Missing commit permission is **not** a blocker — use `.lake/rc10-checkpoints/` receipts.

### Trace

| Field | Value |
|--------|--------|
| EXECUTE | [RC10_EXECUTE.json](../../../Integration/Decisions/RC10_EXECUTE.json) |
| Queue | [RC10_PROOF_OBLIGATION_QUEUE.json](../../../Integration/RC10_PROOF_OBLIGATION_QUEUE.json) |
| First Lean | S1 kinetic energy (reuse T015) |
"""
            write(EPIC, text)

    CHECKPOINTS.mkdir(parents=True, exist_ok=True)
    write(
        CHECKPOINTS / "README.md",
        "RC10 hashed checkpoints (source diffs + receipts). Not a substitute for owner-requested git commits.\n",
    )
    print("RC10_EXECUTE bootstrap written")


if __name__ == "__main__":
    main()
