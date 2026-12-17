"""Scaffold RC10 epic + S0–S9 proof-execution story plans (no Lean implementation)."""
from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PLANS = ROOT / ".cursor" / "plans" / "✅done" / "✅epic_rc10_electron_closure_proof"
INTEGRATION = ROOT / "Integration"
DECISIONS = INTEGRATION / "Decisions"


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text if text.endswith("\n") else text + "\n", encoding="utf-8", newline="\n")


STORIES = [
    {
        "id": "s0",
        "file": "story00_provenance_source_integrity.plan.md",
        "name": "S0 Provenance Source Integrity",
        "overview": "RC8 provenance/circularity audit, SOURCE fingerprint discrepancy, RC9 contract inventory; CONTRACT_COMPLETE for audit docs only.",
        "claim": "Inventory and classify provenance for all 59 registry families; explain RC8 SOURCE 56e0↔09e8 discrepancy; freeze RC9 as CONTRACT_BASELINE_ONLY.",
        "lean": "None required for S0 complete (documentation/audit). Must not claim FORMAL_COMPLETE.",
        "hypotheses": "RC8 Checkpoint B receipts and live THEOREM_REGISTRY.json are authoritative inputs.",
        "prereq": "Releases/v0.3.1/RC8/, THEOREM_REGISTRY.json, Integration/RC9_*",
        "obligations": ["Seven Integration audit artifacts", "Fingerprint report", "RC9 inventory"],
        "modules": "N/A (audit)",
        "numerical": "NOT_REQUIRED for S0; do not invent NUMERICAL_PASS",
        "acceptance": "Artifacts present; discrepancy explained; no G7-PASS; no Lean edits",
        "stop": "Missing delta archive does not block S0 if discrepancy is documented OPEN",
        "kernel": "NOT_RUN for S0",
        "physical": "PHYSICAL_UNRESOLVED / NOT_APPLICABLE per family — audit only",
        "status_gate": "CONTRACT_COMPLETE when deliverables written; never FORMAL_COMPLETE",
    },
    {
        "id": "s1",
        "file": "story01_kinetic_energy_scaling.plan.md",
        "name": "S1 Kinetic Energy Scaling",
        "overview": "First Lean proof tranche: kinetic energy of RC8 finite-core Biot–Savart field — finiteness, positivity, circulation and homothety scaling, relation to helicity.",
        "claim": "For admissible compactly supported div-free ω (RC8/T015 hypotheses), E[u]=½∫|u|² is finite; E scales as Γ² under circulation scaling; homothetic spatial scaling laws as stated; relation/non-relation to H=Γ²(m−6) documented without claiming Euler dynamics.",
        "lean": [
            "theorem integrable_sq_biotSavartVelocity ...",
            "theorem kineticEnergy_nonneg ...",
            "theorem kineticEnergy_homogeneous_circulation ...",
            "theorem kineticEnergy_homothety_scaling ...",
            "theorem kineticEnergy_helicity_relation_statement_or_gap ...",
        ],
        "hypotheses": "T015 A1–A5 field class; C¹_c or stated ContDiff+compact support; div ω=0 where required; no m_e/α inputs.",
        "prereq": "SST_T015 biotSavartVelocity_*; RC8 Story 8–9 modules; SST_T036 field certificate where needed",
        "obligations": ["New energy lemmas under existing T015 or authorized extension", "CPU energy estimate with RC8-canon scales (no m_e fit)"],
        "modules": "SST/FiniteCore Biot–Savart / helicity modules used by T015",
        "numerical": "Pre-register tolerance; CPU binary64 energy estimate; GPU NOT_RUN",
        "acceptance": "KERNEL_VERIFIED for named lemmas + NUMERICAL_PASS for pre-registered CPU gate → FORMAL_COMPLETE only if both; else PARTIAL/BLOCKED",
        "stop": "BLOCKED if energy proof needs unauthorized axioms; BLOCKED if numerical uses electron-mass calibration",
        "kernel": "Required after Lean landing",
        "physical": "PHYSICAL_UNRESOLVED — energy-equivalent mass interpretation deferred",
        "status_gate": "No story ✅ without Lean endpoints + numerical gate",
    },
    {
        "id": "s2",
        "file": "✅story02_general_torus_self_linking.plan.md",
        "name": "S2 General Torus Self-Linking",
        "overview": "T(p,q) reach, ribbon width, self-linking SL_m=m−pq — close T056 mathematical opens.",
        "claim": "Under coprime (p,q) and uniform positive width/reach hypotheses, rotated-ribbon self-linking equals m−pq; meridian linking +1.",
        "lean": [
            "theorem torus_rotated_ribbon_safe_width ...",
            "theorem torus_meridian_linking_one ...",
            "theorem torus_selfLinking_eq_m_sub_pq ...",
        ],
        "hypotheses": "Coprime windings; R0>0; 0<b<1; explicit ε-reach; no electron targets.",
        "prereq": "SST_T054–T056 inventory modules",
        "obligations": ["T056 open obligations from reconciliation"],
        "modules": "SST/FiniteCore/TorusNativeLinking.lean and related",
        "numerical": "Optional Gauss-link / helicity numeric for non-(2,3) sample; pre-register thresholds",
        "acceptance": "KERNEL_VERIFIED on the three endpoints; else PARTIAL",
        "stop": "Do not transfer T(2,3) certificates; BLOCKED if width proof invents PASS",
        "kernel": "Required",
        "physical": "NOT_APPLICABLE / PHYSICAL_UNRESOLVED",
        "status_gate": "FORMAL_COMPLETE only with Lean endpoints",
    },
    {
        "id": "s3",
        "file": "story03_energy_winding_poloidal_gear.plan.md",
        "name": "S3 Energy Winding Poloidal Gear",
        "overview": "Helicity generalisation H=Γ²(m−pq) after S2; connect T057 poloidal gear symmetry without dynamical selection claims.",
        "claim": "If S2 holds, SelfRealization route yields H=Γ²(m−pq) for admissible finite-core lifts; T057 equivariance statements remain conditional geometry.",
        "lean": ["theorem finiteCore_helicity_eq_gammaSq_m_sub_pq ..."],
        "hypotheses": "S2 self-linking; T015 SelfRealization hypotheses",
        "prereq": "S2 FORMAL_COMPLETE or explicit PARTIAL handoff; SST_T015; SST_T057",
        "obligations": ["Generalise strandRibbon self-linking from m−6"],
        "modules": "Helicity / strandTube modules under T015",
        "numerical": "Helicity numeric for at least one non-trefoil sample if available",
        "acceptance": "Depends on S2; else BLOCKED/PARTIAL",
        "stop": "BLOCKED while S2 opens remain",
        "kernel": "Required",
        "physical": "PHYSICAL_UNRESOLVED",
        "status_gate": "No FORMAL_COMPLETE without Lean helicity identity",
    },
    {
        "id": "s4",
        "file": "story04_momentum_inertial_mass.plan.md",
        "name": "S4 Momentum Inertial Mass",
        "overview": "Hydrodynamic momentum finiteness; inertial-mass boost expansion deferred until dynamics readiness.",
        "claim": "J_hd and/or linear momentum integrals finite under A5 decay; boost inertia M_in stated as obligation, not claimed without D-readiness.",
        "lean": [
            "theorem integrable_cross_position_velocity ...",
            "theorem angularMomentum_rotation_equivariance ...",
        ],
        "hypotheses": "T015 A5 decay; reference density ρ0 as explicit hypothesis if used",
        "prereq": "S1 energy lemmas helpful; T015",
        "obligations": ["Boosted energy expansion DEFERRED/BLOCKED until S5"],
        "modules": "T015 velocity field modules",
        "numerical": "Optional momentum integral numeric; no m_e fit",
        "acceptance": "Finiteness lemmas KERNEL_VERIFIED; inertial mass may remain DEFERRED",
        "stop": "Do not claim M_in=2E/c² as proved",
        "kernel": "Required for finiteness claims",
        "physical": "PHYSICAL_UNRESOLVED",
        "status_gate": "PARTIAL allowed if inertia deferred explicitly",
    },
    {
        "id": "s5",
        "file": "story05_euler_material_twist.plan.md",
        "name": "S5 Euler Material Twist",
        "overview": "Euler compatibility test/obstruction + material twist transport — geometry ≠ stationarity.",
        "claim": "Either construct pressure p with (u·∇)u=−∇p for special cases, or prove an obstruction; define material twist transport obligations under hypotheses.",
        "lean": [
            "def eulerPressureCandidate ...",
            "theorem curl_u_cross_omega_condition ...",
            "theorem material_twist_transport_statement_or_gap ...",
        ],
        "hypotheses": "Time-independent lift; regularity as stated; no 3D global regularity claim",
        "prereq": "T015 kinematics; T036 geometry; S1",
        "obligations": ["Beltrami/pressure documentation"],
        "modules": "Finite-core velocity / ribbon modules",
        "numerical": "Optional residual of Euler expression on discrete samples",
        "acceptance": "KERNEL_VERIFIED construction OR documented obstruction theorem",
        "stop": "BLOCKED if claiming Euler solution without pressure",
        "kernel": "Required",
        "physical": "PHYSICAL_UNRESOLVED",
        "status_gate": "No FORMAL_COMPLETE for 'Euler solution' without pressure lemma",
    },
    {
        "id": "s6",
        "file": "story06_current_moment_g_factor.plan.md",
        "name": "S6 Current Moment G Factor",
        "overview": "Charge-current candidate, magnetic moment algebra, g-factor criterion from T058 — no g≈2 fit.",
        "claim": "Construct integrable j_corr from geometric/twist structure; prove g−1 identity instance; forbid numerical g target.",
        "lean": [
            "def geometricCurrentCorrection ...",
            "theorem currentCorrectionMoment_matches_T058 ...",
        ],
        "hypotheses": "T058 moment hypotheses; M>0, Q≠0, L≠0 as needed",
        "prereq": "SST_T058; T054–T057 geometry",
        "obligations": ["Physical current realization remains open if only geometric proxy"],
        "modules": "SST/FiniteCore/CurrentMoment.lean",
        "numerical": "Optional moment integrals; pre-register; no g≈2 acceptance",
        "acceptance": "KERNEL_VERIFIED algebra + explicit non-claim on g≈2",
        "stop": "BLOCKED if g numerical target used as acceptance",
        "kernel": "Required",
        "physical": "PHYSICAL_UNRESOLVED",
        "status_gate": "FORMAL_COMPLETE only for algebraic endpoints, not physical μ_e",
    },
    {
        "id": "s7",
        "file": "story07_symplectic_action_spin.plan.md",
        "name": "S7 Symplectic Action Spin",
        "overview": "Symplectic/action candidates and spinor-lift obligations — no automatic spin-1/2.",
        "claim": "State symplectic/action formalisms under hypotheses; document blockers to spin-1/2 identification from writhe/helicity alone.",
        "lean": ["theorem/action_candidate_or_gap ..."],
        "hypotheses": "Named symplectic hypotheses; ħ not imposed",
        "prereq": "S4–S6 readiness notes",
        "obligations": ["No spin-1/2 from writhe alone"],
        "modules": "To be selected; possibly Madelung-related existing modules as non-claims",
        "numerical": "NOT_REQUIRED unless story claims a numeric gate",
        "acceptance": "KERNEL_VERIFIED for stated lemmas OR explicit DEFERRED with blockers",
        "stop": "BLOCKED if claiming fermionic statistics without structure",
        "kernel": "If Lean lands",
        "physical": "PHYSICAL_UNRESOLVED",
        "status_gate": "May end DEFERRED without false FORMAL_COMPLETE",
    },
    {
        "id": "s8",
        "file": "story08_geometric_alpha_anomaly.plan.md",
        "name": "S8 Geometric Alpha Anomaly",
        "overview": "Geometric alpha/anomaly independence audit vs T059 — no α as input.",
        "claim": "Either derive alternative b(x) law independent of experimental α, or prove 9/5 hypothesis is not hydrodynamically forced; keep QED discrepancy visible.",
        "lean": ["theorem anomaly_coefficient_under_independent_amplitude_or_gap ..."],
        "hypotheses": "No experimental α input; T055 remainder window",
        "prereq": "SST_T055; SST_T059; S5 optional",
        "obligations": ["Multi-target audit update for α"],
        "modules": "TorusTwistAsymptotics / T059 modules",
        "numerical": "Coefficient checks without fitting α",
        "acceptance": "Independence statement KERNEL_VERIFIED or explicit UNRESOLVED retained",
        "stop": "BLOCKED if α used as fit target",
        "kernel": "If Lean lands",
        "physical": "PHYSICAL_UNRESOLVED",
        "status_gate": "No independent α prediction claim",
    },
    {
        "id": "s9",
        "file": "story09_formal_certification_evidence.plan.md",
        "name": "S9 Formal Certification Evidence",
        "overview": "Package RC10 proof evidence under G0–G6 discipline; G7–G9 deferred to v0.4.0.",
        "claim": "Source-bound evidence for RC10 Lean+numerical endpoints only; EXPLORATORY_NOT_CERTIFIED retained.",
        "lean": "No new physics theorems; certify replay of S1–S8 modules",
        "hypotheses": "Owner RC10_EXECUTE for certify packaging if required",
        "prereq": "S0–S8 statuses honest",
        "obligations": ["VALIDATION.md RC10 section", "certify/CI for landed proofs"],
        "modules": "Verification/certify.py",
        "numerical": "Re-run story numerical gates as NOT_RUN→PASS only if executed",
        "acceptance": "Evidence pack without RELEASE_QUALIFIED or CURRENT advance",
        "stop": "Do not invent G7–G9 PASS; do not auto-commit/push",
        "kernel": "Required for any claimed KERNEL_VERIFIED aggregation",
        "physical": "PHYSICAL_UNRESOLVED",
        "status_gate": "Epic close only if proof stories meet their gates or are explicitly DEFERRED",
    },
]


def story_md(s: dict) -> str:
    lean = s["lean"]
    if isinstance(lean, list):
        lean_block = "\n".join(f"  - `{x}`" for x in lean)
    else:
        lean_block = str(lean)
    return f"""---
name: {s['name']}
overview: "{s['overview']}"
todos:
  - id: derive
    content: Exact claim + Lean statements + hypotheses
    status: pending
  - id: implement
    content: Lean endpoints (or explicit DEFERRED/BLOCKED)
    status: pending
  - id: numerical
    content: Pre-registered numerical gate if claimed
    status: pending
  - id: verify
    content: Kernel/certify + status vocabulary update
    status: pending
isProject: true
---

# {s['name']}

Parent: [epic.plan.md](epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

{s['claim']}

## Proposed Lean theorem-statements

{lean_block}

## Minimal hypotheses

{s['hypotheses']}

## Existing Lean prerequisites

{s['prereq']}

## New proof obligations

{s['obligations'] if isinstance(s['obligations'], str) else chr(10).join('- ' + o for o in s['obligations'])}

## Named source modules

{s['modules']}

## Numerical tests

{s['numerical']}

## Acceptance criteria (pre-registered)

{s['acceptance']}

## Stop rules / blockers

{s['stop']}

## Kernel / axiom audit expectation

{s['kernel']}

## Physical application status

{s['physical']}

## Status vocabulary

Allowed: CONTRACT_COMPLETE, DERIVATION_COMPLETE, IMPLEMENTED, KERNEL_VERIFIED, NUMERICAL_PASS, FORMAL_COMPLETE, PARTIAL, BLOCKED, PHYSICAL_UNRESOLVED, DEFERRED.

**A plan, definition, contract, or TODO list is never FORMAL_COMPLETE.**

## Work

- [ ] Freeze claim + Lean names
- [ ] Implement or mark BLOCKED/DEFERRED with evidence
- [ ] Run numerical gate if claimed (else leave NOT_RUN and do not claim NUMERICAL_PASS)
- [ ] Kernel/certify for landed Lean
- [ ] Update Trace status honestly

## Trace

| Field | Value |
|--------|--------|
| Status | PLAN |
| Proof status | not FORMAL_COMPLETE |
| Commit | owner-requested only |
"""


def epic_md() -> str:
    index = "\n".join(
        f"{i}. [ ] [{s['name']}]({s['file']})" for i, s in enumerate(STORIES)
    )
    return f"""---
name: Epic RC10 Electron Closure Proof
overview: "RC10 mathematical proof-execution tranche on frozen RC9 contracts + RC8 math baseline. Lean+numerical complete-bar. G7–G9 deferred to v0.4.0. No auto-commits/push/release."
todos:
  - id: s0
    content: S0 provenance, source integrity, proof-gap audit
    status: in_progress
  - id: s1
    content: S1 kinetic energy and homothetic scaling
    status: pending
  - id: s2
    content: S2 general T(p,q) reach/width/self-linking
    status: pending
  - id: s3
    content: S3 energy-winding and Poloidal Gear
    status: pending
  - id: s4
    content: S4 hydrodynamic momentum and inertial mass
    status: pending
  - id: s5
    content: S5 Euler compatibility and material twist
    status: pending
  - id: s6
    content: S6 current, magnetic moment, g-factor
    status: pending
  - id: s7
    content: S7 symplectic structure, action, spin
    status: pending
  - id: s8
    content: S8 geometric alpha, anomaly, multi-target
    status: pending
  - id: s9
    content: S9 formal certification and release-evidence
    status: pending
isProject: true
---

# SST-Lean — RC10 Electron Closure Proof Epic

## Authority

- **Proof bar (1B):** Lean kernel-checked + reproduceerbare numeriek.
- **Placement (2B):** New RC10 epic; RC9 remains **CONTRACT_BASELINE_ONLY** / CONTRACT_COMPLETE for contracts.
- **Math baseline:** RC8 `v0.3.1-RC8` Checkpoint B unless newer source-bound kernel certificates are demonstrated.
- **Status:** EXPLORATORY_NOT_CERTIFIED; RELEASE_QUALIFIED=false; CURRENT unchanged.
- **G7–G9:** deferred to v0.4.0.
- **Git:** no automatic commits, pushes, or release promotion.

## Non-goals

- Second documentation-only epic
- Claiming FORMAL_COMPLETE from plans/contracts
- Physical Electron Closure CERTIFIED
- Auto-allocation of theorem IDs without story acceptance

## Story index

{index}

## Status vocabulary

CONTRACT_COMPLETE · DERIVATION_COMPLETE · IMPLEMENTED · KERNEL_VERIFIED · NUMERICAL_PASS · FORMAL_COMPLETE · PARTIAL · BLOCKED · PHYSICAL_UNRESOLVED · DEFERRED

## First execution tranche

After S0 audit artifacts are accepted: **S1** kinetic energy Lean proof tranche (finiteness, positivity, circulation scaling, homothety, helicity relation/gap) using T015 where possible — **implementation only after owner review of this epic**.

## Trace

| Field | Value |
|--------|--------|
| Issued | {utc_now()} |
| S0 artifacts | Integration/RC8_PROVENANCE_AUDIT.md et al. |
| Decision | Integration/Decisions/RC10_PLAN.json |
| EXECUTE Lean S1–S9 | awaiting owner review after S0 |
"""


def decision_json() -> dict:
    return {
        "schema_version": 1,
        "record_id": "RC10_PLAN",
        "decision_date": utc_now()[:10],
        "authorization": "RC10_PLAN_AND_S0_AUDIT",
        "authorization_scope": "phase0_audit_plus_epic_scaffold",
        "proof_bar": "lean_kernel_plus_reproducible_numerical",
        "placement": "RC10_new_epic_RC9_contract_baseline_only",
        "math_baseline": "v0.3.1-RC8",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "release_qualified": False,
        "current_release_advance": False,
        "g7_g8_g9": "DEFERRED_TO_v0.4.0",
        "git_policy": {
            "automatic_commits": False,
            "push": False,
            "commits_require_explicit_owner_ask": True,
        },
        "excluded": [
            "sorry",
            "admit",
            "unauthorized_axioms",
            "automatic_commits",
            "push",
            "release_promotion",
            "CURRENT_RELEASE advance",
            "G7_G8_G9_PASS_invention",
        ],
        "s1_to_s9_lean_implementation": "NOT_AUTHORIZED_UNTIL_OWNER_REVIEW_OF_EPIC",
        "authorized_now": [
            "RC8 provenance audit deliverables",
            "RC10 epic + story plan scaffold",
            "RC9 CONTRACT_COMPLETE annotation",
        ],
    }


def annotate_rc9() -> None:
    epic = ROOT / ".cursor" / "plans" / "✅done" / "✅epic_rc9_electron_closure" / "✅epic.plan.md"
    stub = ROOT / ".cursor" / "plans" / "✅done" / "✅epic_rc9_electron_closure" / "epic.plan.md"
    note = (
        "\n\n## RC10 annotation (do not remove history)\n\n"
        f"**CONTRACT_BASELINE_ONLY / CONTRACT_COMPLETE** as of {utc_now()}. "
        "Stories 00–20 delivered research contracts only. "
        "Do **not** claim FORMAL_COMPLETE or missing Lean for RC8 B1–B5 / Story 10 / Checkpoint B. "
        "Proof execution continues under `.cursor/plans/✅done/✅epic_rc10_electron_closure_proof/`.\n"
    )
    if epic.exists():
        text = epic.read_text(encoding="utf-8")
        if "CONTRACT_BASELINE_ONLY" not in text:
            write(epic, text.rstrip() + note)
    if stub.exists():
        text = stub.read_text(encoding="utf-8")
        if "CONTRACT_BASELINE_ONLY" not in text:
            write(stub, text.rstrip() + "\n\nAlso see ✅epic.plan.md — CONTRACT_BASELINE_ONLY.\n")


def prepend_validation() -> None:
    path = ROOT / "VALIDATION.md"
    text = path.read_text(encoding="utf-8")
    block = (
        "## RC10 S0 · RC8 provenance and circularity audit\n\n"
        "Phase-0 audit deliverables written under `Integration/RC8_*` and "
        "`Integration/RC9_INDEPENDENT_DERIVATION_ROADMAP.md`. "
        "RC9 annotated CONTRACT_BASELINE_ONLY. "
        "SOURCE discrepancy 56e0↔09e8 explained (delta missing; exporter verify-only still OPEN). "
        "G7–G9 NOT_RUN. EXPLORATORY_NOT_CERTIFIED. No Lean/release edits. No auto-commits.\n"
        "[Audit](Integration/RC8_PROVENANCE_AUDIT.md) · "
        "[Fingerprints](Integration/RC8_SOURCE_FINGERPRINT_REPORT.json) · "
        "[RC10 epic](.cursor/plans/✅done/✅epic_rc10_electron_closure_proof/✅epic.plan.md).\n\n"
    )
    marker = "# SST-Lean validation\n"
    if "RC10 S0" in text:
        return
    if text.startswith(marker):
        write(path, marker + "\n" + block + text[len(marker) :].lstrip("\n"))
    else:
        write(path, block + text)


def main() -> None:
    write(PLANS / "epic.plan.md", epic_md())
    for s in STORIES:
        write(PLANS / s["file"], story_md(s))
    write(
        DECISIONS / "RC10_PLAN.json",
        __import__("json").dumps(decision_json(), indent=2, sort_keys=True) + "\n",
    )
    # fix write for json with newline via Path
    (DECISIONS / "RC10_PLAN.json").write_text(
        __import__("json").dumps(decision_json(), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    annotate_rc9()
    prepend_validation()
    # sync cursor plan todos lightly
    print("scaffolded", PLANS)


if __name__ == "__main__":
    main()
