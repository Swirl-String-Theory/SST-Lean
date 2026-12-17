"""Commit RC9 Stories 02–20 one-by-one with epic/VALIDATION progress updates."""
from __future__ import annotations

import re
import subprocess
import textwrap
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EPIC = ROOT / ".cursor" / "plans" / "✅done" / "✅epic_rc9_electron_closure" / "epic.plan.md"
VALIDATION = ROOT / "VALIDATION.md"
PLANS = ROOT / ".cursor" / "plans" / "✅done" / "✅epic_rc9_electron_closure"

STORIES = {
    "02": {
        "subject": "Add RC9 claim registries and theorem-to-derivation matrix",
        "body": [
            "Seed Formal/Physical claim registries and the §31 matrix through T080.",
            "Overlay D0–D9, TC00–TC10, and L01–L11 rows stay NOT_VALIDATED / NOT_RUN.",
        ],
        "files": [
            "Integration/THEOREM_TO_DERIVATION_MATRIX.json",
            "Integration/THEOREM_TO_DERIVATION_MATRIX.csv",
            "Integration/FORMAL_CLAIM_REGISTRY.json",
            "Integration/PHYSICAL_CLAIM_REGISTRY.json",
            "Integration/RC9_Story02.md",
            "Verification/rc9_story_deliverables.py",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story02_claim_registries_and_matrix.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story02_claim_registries_and_matrix.plan.md",
        ],
        "validation": (
            "## RC9 Story 02 · Claim registries and theorem-to-derivation matrix\n\n"
            "Skeleton Formal/Physical claim registries and the fourteen-column "
            "`THEOREM_TO_DERIVATION_MATRIX` cover T054–T080 plus D0–D9 / TC00–TC10 / "
            "L01–L11 overlays. No physical validation claims. No registry allocation.\n"
            "[Matrix](Integration/THEOREM_TO_DERIVATION_MATRIX.json) · "
            "[Formal](Integration/FORMAL_CLAIM_REGISTRY.json) · "
            "[Physical](Integration/PHYSICAL_CLAIM_REGISTRY.json).\n"
        ),
        "index_old": "2. [ ] [Claim registries and theorem-to-derivation matrix](story02_claim_registries_and_matrix.plan.md)",
        "index_new": "2. [x] [Claim registries and theorem-to-derivation matrix](✅story02_claim_registries_and_matrix.plan.md)",
        "todo_id": "story02",
    },
    "03": {
        "subject": "Reconcile RC9 ITG families T054–T059 under KEEP_VERIFIED",
        "body": [
            "Map historical T054–T059 claims to live Lean families and open obligations.",
            "Retain RC8 KEEP_VERIFIED; no T(p,q) transfer or physical EM/spin claims.",
        ],
        "files": [
            "Integration/RC9_Story03_ITG_RECONCILE.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story03_itg_t054_t059_reconcile.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story03_itg_t054_t059_reconcile.plan.md",
        ],
        "validation": (
            "## RC9 Story 03 · ITG T054–T059 KEEP_VERIFIED reconcile\n\n"
            "Written map from historical ITG claims to registered Lean families, "
            "including T056 opens. KEEP_VERIFIED retained. Explicit non-claims for "
            "T(p,q) transfer and physical EM/spin realization.\n"
            "[Reconcile](Integration/RC9_Story03_ITG_RECONCILE.md).\n"
        ),
        "index_old": "3. [ ] [ITG T054–T059 reconcile](story03_itg_t054_t059_reconcile.plan.md)",
        "index_new": "3. [x] [ITG T054–T059 reconcile](✅story03_itg_t054_t059_reconcile.plan.md)",
        "todo_id": "story03",
    },
    "04": {
        "subject": "Document RC9 T060 diagnostics boundary and P2/P3 handoff",
        "body": [
            "Keep T060 on the research ledger; epic continuum continues through T080.",
            "Record diagnostic handoff into Stories 08–17 without inventing G5 PASS.",
        ],
        "files": [
            "Integration/RC9_Story04_T060_BOUNDARY.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story04_t060_diagnostics_boundary.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story04_t060_diagnostics_boundary.plan.md",
        ],
        "validation": (
            "## RC9 Story 04 · T060 diagnostics boundary\n\n"
            "T060 remains a supplementary research-ledger diagnostic. Epic continuum "
            "does not end at T060; handoff matrix points to Stories 08–17. Official G5 "
            "integration stays NOT_RUN.\n"
            "[Boundary](Integration/RC9_Story04_T060_BOUNDARY.md).\n"
        ),
        "index_old": "4. [ ] [T060 diagnostics boundary](story04_t060_diagnostics_boundary.plan.md)",
        "index_new": "4. [x] [T060 diagnostics boundary](✅story04_t060_diagnostics_boundary.plan.md)",
        "todo_id": "story04",
    },
    "05": {
        "subject": "Bridge RC8 field foundations into RC9 T061–T062 contracts",
        "body": [
            "Inventory RC7/RC8 field evidence and prefer reuse of T015/T036.",
            "No new theorem families when overlap is exact.",
        ],
        "files": [
            "Integration/RC9_Story05_FIELD_BRIDGE.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story05_rc8_field_foundations_bridge.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story05_rc8_field_foundations_bridge.plan.md",
        ],
        "validation": (
            "## RC9 Story 05 · RC8 field foundations bridge\n\n"
            "Authorized field inventory bridges into T061–T062 with reuse of "
            "`SST_T015` / RC7–T036 where overlap is exact. No silent allocation.\n"
            "[Bridge](Integration/RC9_Story05_FIELD_BRIDGE.md).\n"
        ),
        "index_old": "5. [ ] [RC8 field foundations bridge](story05_rc8_field_foundations_bridge.plan.md)",
        "index_new": "5. [x] [RC8 field foundations bridge](✅story05_rc8_field_foundations_bridge.plan.md)",
        "todo_id": "story05",
    },
    "06": {
        "subject": "Record RC9 D0 provenance skeleton and TC00–TC02 contracts",
        "body": [
            "Reserve circularity C1–C6 and D1 readiness without inventing TC00 PASS.",
            "Missing history keeps TC00 UNRESOLVED.",
        ],
        "files": [
            "Integration/RC9_D0_provenance_skeleton.json",
            "Integration/RC9_Story06_D0_PROVENANCE.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story06_d0_provenance_tc00_tc02.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story06_d0_provenance_tc00_tc02.plan.md",
        ],
        "validation": (
            "## RC9 Story 06 · D0 provenance and TC00–TC02\n\n"
            "Provenance/circularity skeleton and TC00–TC02 contracts recorded. "
            "TC00 remains UNRESOLVED without complete history. No mass prediction "
            "from closure-defined density.\n"
            "[D0](Integration/RC9_Story06_D0_PROVENANCE.md) · "
            "[Skeleton](Integration/RC9_D0_provenance_skeleton.json).\n"
        ),
        "index_old": "6. [ ] [D0 provenance TC00–TC02](story06_d0_provenance_tc00_tc02.plan.md)",
        "index_new": "6. [x] [D0 provenance TC00–TC02](✅story06_d0_provenance_tc00_tc02.plan.md)",
        "todo_id": "story06",
    },
    "07": {
        "subject": "Contract RC9 T061–T065 carrier dynamics without duplicate allocation",
        "body": [
            "Prefer REUSE of T015 for FiniteCoreBiotSavart; leave T061–T065 unallocated.",
            "Research contracts only; no 3D regularity or automatic stability PASS.",
        ],
        "files": [
            "Integration/RC9_T061_T065_CONTRACTS.json",
            "Integration/RC9_Story07_T061_T065.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story07_t061_t065_carrier_dynamics.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story07_t061_t065_carrier_dynamics.plan.md",
        ],
        "validation": (
            "## RC9 Story 07 · T061–T065 carrier dynamics\n\n"
            "Per-ID research contracts with T062 marked REUSE `SST_T015`. No registry "
            "writes in this tranche.\n"
            "[Contracts](Integration/RC9_T061_T065_CONTRACTS.json).\n"
        ),
        "index_old": "7. [ ] [T061–T065 carrier dynamics](story07_t061_t065_carrier_dynamics.plan.md)",
        "index_new": "7. [x] [T061–T065 carrier dynamics](✅story07_t061_t065_carrier_dynamics.plan.md)",
        "todo_id": "story07",
    },
    "08": {
        "subject": "Contract RC9 independent scales T066–T068",
        "body": [
            "Document residual free scales for circulation, core radius, and swirl speed.",
            "No absolute mass or alpha identification in this story.",
        ],
        "files": [
            "Integration/RC9_T066_T068_CONTRACTS.json",
            "Integration/RC9_Story08_T066_T068.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story08_t066_t068_independent_scales.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story08_t066_t068_independent_scales.plan.md",
        ],
        "validation": (
            "## RC9 Story 08 · Independent scales T066–T068\n\n"
            "Independent scale contracts with residual freedoms listed. Absolute mass "
            "and α prediction deferred to later stories.\n"
            "[Contracts](Integration/RC9_T066_T068_CONTRACTS.json).\n"
        ),
        "index_old": "8. [ ] [T066–T068 independent scales](story08_t066_t068_independent_scales.plan.md)",
        "index_new": "8. [x] [T066–T068 independent scales](✅story08_t066_t068_independent_scales.plan.md)",
        "todo_id": "story08",
    },
    "09": {
        "subject": "Contract RC9 T069 inertial mass D1 without physical PASS",
        "body": [
            "Outline D1a readiness and forbidden circular mass inputs.",
            "Workbench lanes remain NOT_RUN; family stays unallocated.",
        ],
        "files": [
            "Integration/RC9_T069_CONTRACT.json",
            "Integration/RC9_Story09_T069_D1.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story09_t069_inertial_mass.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story09_t069_inertial_mass.plan.md",
        ],
        "validation": (
            "## RC9 Story 09 · T069 inertial mass / D1\n\n"
            "D1 research contract only. Workbench lanes NOT_RUN. Physical PASS not claimed.\n"
            "[Contract](Integration/RC9_T069_CONTRACT.json).\n"
        ),
        "index_old": "9. [ ] [T069 inertial mass](story09_t069_inertial_mass.plan.md)",
        "index_new": "9. [x] [T069 inertial mass](✅story09_t069_inertial_mass.plan.md)",
        "todo_id": "story09",
    },
    "10": {
        "subject": "Contract RC9 D3 causal propagation gate",
        "body": [
            "Record D3 criteria and explicit non-claim of relativistic electron proof.",
            "Blockers include missing D0 provenance and unfinished swirl-speed inputs.",
        ],
        "files": [
            "Integration/RC9_Story10_D3.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story10_d3_causal_propagation.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story10_d3_causal_propagation.plan.md",
        ],
        "validation": (
            "## RC9 Story 10 · D3 causal propagation\n\n"
            "Causal propagation contract recorded. D3 prep is not a relativistic "
            "electron proof.\n"
            "[D3](Integration/RC9_Story10_D3.md).\n"
        ),
        "index_old": "10. [ ] [D3 causal propagation](story10_d3_causal_propagation.plan.md)",
        "index_new": "10. [x] [D3 causal propagation](✅story10_d3_causal_propagation.plan.md)",
        "todo_id": "story10",
    },
    "11": {
        "subject": "Contract RC9 D4 symplectic action without silent T081+ IDs",
        "body": [
            "Inventory cross-cutting symplectic names without new theorem allocation.",
            "Block ħ emergence or spin-1/2 from writhe alone.",
        ],
        "files": [
            "Integration/RC9_Story11_D4.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story11_d4_symplectic_action.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story11_d4_symplectic_action.plan.md",
        ],
        "validation": (
            "## RC9 Story 11 · D4 symplectic action\n\n"
            "Symplectic action contract with named blockers. No silent T081+ allocation.\n"
            "[D4](Integration/RC9_Story11_D4.md).\n"
        ),
        "index_old": "11. [ ] [D4 symplectic action](story11_d4_symplectic_action.plan.md)",
        "index_new": "11. [x] [D4 symplectic action](✅story11_d4_symplectic_action.plan.md)",
        "todo_id": "story11",
    },
    "12": {
        "subject": "Contract RC9 T070 rest energy D5 as BLOCKED pending D1–D3",
        "body": [
            "Reject horn-closure calibrated reconstruction as independent prediction.",
            "Keep T070 unallocated until D1–D3 readiness opens.",
        ],
        "files": [
            "Integration/RC9_T070_CONTRACT.json",
            "Integration/RC9_Story12_T070_D5.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story12_t070_rest_energy.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story12_t070_rest_energy.plan.md",
        ],
        "validation": (
            "## RC9 Story 12 · T070 rest energy / D5\n\n"
            "Rest-energy gate remains BLOCKED on D1–D3 readiness. Calibrated horn "
            "reconstruction is rejected as an independent prediction.\n"
            "[Contract](Integration/RC9_T070_CONTRACT.json).\n"
        ),
        "index_old": "12. [ ] [T070 rest energy](story12_t070_rest_energy.plan.md)",
        "index_new": "12. [x] [T070 rest energy](✅story12_t070_rest_energy.plan.md)",
        "todo_id": "story12",
    },
    "13": {
        "subject": "Seed RC9 Trefoil Closure TC03–TC10 gate table as NOT_RUN",
        "body": [
            "Record Workbench Trefoil Closure gates without inventing physical alpha PASS.",
            "Unexecuted lanes stay NOT_RUN.",
        ],
        "files": [
            "Integration/RC9_TC03_TC10_GATE_TABLE.json",
            "Integration/RC9_Story13_TC03_TC10.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story13_trefoil_closure_tc03_tc10.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story13_trefoil_closure_tc03_tc10.plan.md",
        ],
        "validation": (
            "## RC9 Story 13 · Trefoil Closure TC03–TC10\n\n"
            "Gate table seeded with all TC03–TC10 as NOT_RUN. No physical α PASS from "
            "numerical deviation alone.\n"
            "[Gate table](Integration/RC9_TC03_TC10_GATE_TABLE.json).\n"
        ),
        "index_old": "13. [ ] [Trefoil Closure TC03–TC10](story13_trefoil_closure_tc03_tc10.plan.md)",
        "index_new": "13. [x] [Trefoil Closure TC03–TC10](✅story13_trefoil_closure_tc03_tc10.plan.md)",
        "todo_id": "story13",
    },
    "14": {
        "subject": "Contract RC9 electromagnetic closure T071–T074",
        "body": [
            "Require conserved current before Q or alpha identification.",
            "Reject calibrated alpha injection as independent prediction.",
        ],
        "files": [
            "Integration/RC9_T071_T074_CONTRACTS.json",
            "Integration/RC9_Story14_T071_T074.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story14_t071_t074_em.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story14_t071_t074_em.plan.md",
        ],
        "validation": (
            "## RC9 Story 14 · EM closure T071–T074\n\n"
            "EM research contracts recorded. Conserved current precedes Q/α "
            "identification; calibrated α injection rejected.\n"
            "[Contracts](Integration/RC9_T071_T074_CONTRACTS.json).\n"
        ),
        "index_old": "14. [ ] [T071–T074 EM](story14_t071_t074_em.plan.md)",
        "index_new": "14. [x] [T071–T074 EM](✅story14_t071_t074_em.plan.md)",
        "todo_id": "story14",
    },
    "15": {
        "subject": "Contract RC9 spin and statistics T075–T077",
        "body": [
            "Keep spin contracts blocked until D4 readiness.",
            "Forbid imposed ħ/2 as a derivation.",
        ],
        "files": [
            "Integration/RC9_T075_T077_CONTRACTS.json",
            "Integration/RC9_Story15_T075_T077.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story15_t075_t077_spin.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story15_t075_t077_spin.plan.md",
        ],
        "validation": (
            "## RC9 Story 15 · Spin T075–T077\n\n"
            "Spin/statistics contracts recorded. No imposed ħ/2 derivation; blocked "
            "until D4 readiness.\n"
            "[Contracts](Integration/RC9_T075_T077_CONTRACTS.json).\n"
        ),
        "index_old": "15. [ ] [T075–T077 spin](story15_t075_t077_spin.plan.md)",
        "index_new": "15. [x] [T075–T077 spin](✅story15_t075_t077_spin.plan.md)",
        "todo_id": "story15",
    },
    "16": {
        "subject": "Contract RC9 T078 magnetic moment without T059/T060 transfer",
        "body": [
            "Separate g≈2 kinematics from anomaly claims.",
            "Explicit non-claim from T059/T060 diagnostics alone.",
        ],
        "files": [
            "Integration/RC9_T078_CONTRACT.json",
            "Integration/RC9_Story16_T078_D8.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story16_t078_magnetic_moment.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story16_t078_magnetic_moment.plan.md",
        ],
        "validation": (
            "## RC9 Story 16 · T078 magnetic moment\n\n"
            "Magnetic-moment contract recorded with explicit non-claim from T059/T060 "
            "diagnostics alone.\n"
            "[Contract](Integration/RC9_T078_CONTRACT.json).\n"
        ),
        "index_old": "16. [ ] [T078 magnetic moment](story16_t078_magnetic_moment.plan.md)",
        "index_new": "16. [x] [T078 magnetic moment](✅story16_t078_magnetic_moment.plan.md)",
        "todo_id": "story16",
    },
    "17": {
        "subject": "Contract RC9 T079–T080 joint closure endpoint without certification",
        "body": [
            "Acknowledge T080 as Electron Closure roadmap endpoint.",
            "Keep blind/reveal NOT_RUN and status EXPLORATORY_NOT_CERTIFIED.",
        ],
        "files": [
            "Integration/RC9_T079_T080_CONTRACTS.json",
            "Integration/RC9_Story17_T079_T080.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story17_t079_t080_joint_and_falsifiers.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story17_t079_t080_joint_and_falsifiers.plan.md",
        ],
        "validation": (
            "## RC9 Story 17 · T079–T080 joint closure and falsifiers\n\n"
            "Joint closure / falsifier contracts through T080. Blind/reveal NOT_RUN. "
            "No CERTIFIED promotion.\n"
            "[Contracts](Integration/RC9_T079_T080_CONTRACTS.json).\n"
        ),
        "index_old": "17. [ ] [T079–T080 joint and falsifiers](story17_t079_t080_joint_and_falsifiers.plan.md)",
        "index_new": "17. [x] [T079–T080 joint and falsifiers](✅story17_t079_t080_joint_and_falsifiers.plan.md)",
        "todo_id": "story17",
    },
    "18": {
        "subject": "Track RC9 Lean L01–L11 candidates without inventing proofs",
        "body": [
            "Preserve L01–L11 labels as OPEN candidate tracking only.",
            "No registry writes and no physical promotion from algebra alone.",
        ],
        "files": [
            "Integration/RC9_L01_L11_CANDIDATES.json",
            "Integration/RC9_Story18_L01_L11.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story18_lean_l01_l11_candidates.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story18_lean_l01_l11_candidates.plan.md",
        ],
        "validation": (
            "## RC9 Story 18 · Lean L01–L11 candidates\n\n"
            "L01–L11 tracked as OPEN candidates. Lean implementation NOT_STARTED. "
            "No registry write.\n"
            "[Candidates](Integration/RC9_L01_L11_CANDIDATES.json).\n"
        ),
        "index_old": "18. [ ] [Lean L01–L11 candidates](story18_lean_l01_l11_candidates.plan.md)",
        "index_new": "18. [x] [Lean L01–L11 candidates](✅story18_lean_l01_l11_candidates.plan.md)",
        "todo_id": "story18",
    },
    "19": {
        "subject": "Defer RC9 P4 extended SST domains after T080",
        "body": [
            "Inventory extended SST domains as DEFERRED after Electron Closure endpoint.",
            "No new theorem IDs or broad programs in this story.",
        ],
        "files": [
            "Integration/DEFERRED_RESEARCH.md",
            "Integration/RC9_Story19_P4_DEFERRED.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story19_p4_extended_sst_deferred.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story19_p4_extended_sst_deferred.plan.md",
        ],
        "validation": (
            "## RC9 Story 19 · P4 extended SST deferred\n\n"
            "Extended SST domains inventoried as DEFERRED after T080. No new theorem "
            "IDs in this story.\n"
            "[Deferred](Integration/DEFERRED_RESEARCH.md).\n"
        ),
        "index_old": "19. [ ] [P4 extended SST deferred](story19_p4_extended_sst_deferred.plan.md)",
        "index_new": "19. [x] [P4 extended SST deferred](✅story19_p4_extended_sst_deferred.plan.md)",
        "todo_id": "story19",
    },
}


def run(cmd: list[str]) -> None:
    print("+", " ".join(cmd))
    subprocess.run(cmd, cwd=ROOT, check=True)


def mark_epic_todo(todo_id: str) -> None:
    text = EPIC.read_text(encoding="utf-8")
    text = re.sub(
        rf"(  - id: {re.escape(todo_id)}\n    content: .*?\n    status: )pending",
        r"\1completed",
        text,
        count=1,
    )
    EPIC.write_text(text, encoding="utf-8", newline="\n")


def update_epic_index(old: str, new: str) -> None:
    text = EPIC.read_text(encoding="utf-8")
    if old not in text:
        # already updated or different checkbox state
        alt = old.replace("[ ]", "[x]")
        if alt in text and "✅" not in alt.split("](")[-1]:
            text = text.replace(alt, new)
        elif new not in text:
            raise SystemExit(f"index line missing: {old}")
    else:
        text = text.replace(old, new)
    EPIC.write_text(text, encoding="utf-8", newline="\n")


def prepend_validation(block: str) -> None:
    text = VALIDATION.read_text(encoding="utf-8")
    marker = "# SST-Lean validation\n"
    if not text.startswith(marker):
        raise SystemExit("unexpected VALIDATION header")
    # insert after title
    rest = text[len(marker) :]
    if block.splitlines()[0] in text:
        return
    VALIDATION.write_text(marker + "\n" + block + "\n" + rest.lstrip("\n"), encoding="utf-8", newline="\n")


def commit_story(num: str) -> None:
    meta = STORIES[num]
    mark_epic_todo(meta["todo_id"])
    update_epic_index(meta["index_old"], meta["index_new"])
    prepend_validation(meta["validation"])

    # stage story files that exist (deleted old plan + new ✅ plan)
    paths = [
        "VALIDATION.md",
        ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅epic.plan.md",
        *meta["files"],
    ]
    existing = []
    for rel in paths:
        p = ROOT / rel
        # git needs path even if deleted for D entries
        existing.append(rel)
    run(["git", "add", "--"] + existing)
    msg = meta["subject"] + ".\n\n" + "\n".join(f"- {b}" for b in meta["body"]) + "\n"
    run(["git", "commit", "-m", msg])
    run(["git", "log", "-1", "--format=%B"])


def close_story20() -> None:
    # finalize epic status language for Story 20 close-out
    now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    plan = PLANS / "story20_rc9_execute_gate.plan.md"
    text = plan.read_text(encoding="utf-8")
    text = text.replace(
        "  - id: epic-closeout\n    content: Close Story 20 only after Stories 00–19 acceptance + final Trace/status checklist\n    status: pending",
        "  - id: epic-closeout\n    content: Close Story 20 only after Stories 00–19 acceptance + final Trace/status checklist\n    status: completed",
    )
    text = text.replace("- [ ] Stories 00–19 each accepted (or explicitly deferred with Trace note)",
                        "- [x] Stories 00–19 each accepted (or explicitly deferred with Trace note)")
    text = text.replace("- [ ] Epic story index and Trace reflect final continuum state through T080",
                        "- [x] Epic story index and Trace reflect final continuum state through T080")
    text = text.replace(
        "- [ ] Scientific status still `EXPLORATORY / NOT CERTIFIED`; `RELEASE_QUALIFIED=false` unless a later owner decision says otherwise",
        "- [x] Scientific status still `EXPLORATORY / NOT CERTIFIED`; `RELEASE_QUALIFIED=false` unless a later owner decision says otherwise",
    )
    text = text.replace(
        "- [ ] No silent Canon / CURRENT / push from this gate alone",
        "- [x] No silent Canon / CURRENT / push from this gate alone",
    )
    text = text.replace(
        "- [ ] Then `✅`-rename this plan and check it off in the epic index",
        "- [x] Then `✅`-rename this plan and check it off in the epic index",
    )
    text = text.replace("| Status | OPEN — opening auth recorded; close-out pending end of epic |",
                        f"| Status | COMPLETE — close-out {now} |")
    text = text.replace(
        "| Commit | Opening decision was recorded with Story 01; Story 20 close-out commit comes only when this story actually completes |",
        "| Commit | Close-out commit in this story |",
    )
    done = PLANS / "✅story20_rc9_execute_gate.plan.md"
    if done.exists():
        done.unlink()
    plan.write_text(text, encoding="utf-8", newline="\n")
    plan.rename(done)

    # epic: mark story20 complete + index + status language
    epic = EPIC.read_text(encoding="utf-8")
    epic = re.sub(
        r"(  - id: story20\n    content: .*?\n    status: )pending",
        r"\1completed",
        epic,
        count=1,
    )
    epic = epic.replace(
        "20. [ ] [RC9 EXECUTE gate](story20_rc9_execute_gate.plan.md) — opening auth recorded; close-out at end of epic",
        "20. [x] [RC9 EXECUTE gate](✅story20_rc9_execute_gate.plan.md) — close-out complete",
    )
    epic = epic.replace(
        "| Story 20 | OPEN. Opening EXECUTE is recorded; do not treat Story 20 as complete until Stories 00–19 close-out. |",
        f"| Story 20 | COMPLETE ({now}). Stories 00–19 accepted as research contracts; scientific status remains EXPLORATORY / NOT CERTIFIED; RELEASE_QUALIFIED=false. |",
    )
    # Status paragraph
    epic = epic.replace(
        "**Status:** Whole-epic owner `RC9 EXECUTE` (amended 2026-12-17) is in force. Story 01 complete. Story 20 opening auth is recorded but Story 20 itself stays **open** until Stories 00–19 close-out. Remaining stories run sequentially under the same authorization. Scientific status remains `EXPLORATORY / NOT CERTIFIED`. `RELEASE_QUALIFIED=false`.",
        "**Status:** Whole-epic owner `RC9 EXECUTE` (amended 2026-12-17) completed through Stories 00–20 close-out. Scientific status remains `EXPLORATORY / NOT CERTIFIED`. `RELEASE_QUALIFIED=false`. Research contracts for T061–T080 are recorded without inventing physical PASS or silent registry allocation.",
    )
    EPIC.write_text(epic, encoding="utf-8", newline="\n")

    # closeout note
    closeout = ROOT / "Integration" / "RC9_Story20_CLOSEOUT.md"
    closeout.write_text(
        textwrap.dedent(
            f"""\
            # RC9 Story 20 · EXECUTE gate close-out

            **Issued:** {now}
            **Decision:** [RC9_EXECUTE.json](Decisions/RC9_EXECUTE.json)

            ## Close-out checklist

            - Stories 00–19 accepted as research-contract / reconcile deliverables
            - Continuum through T080 retained
            - Scientific status: EXPLORATORY / NOT CERTIFIED
            - RELEASE_QUALIFIED=false
            - No Canon pin change, CURRENT advance, or push from this gate

            ## Explicit non-claims

            - T061–T080 remain unallocated candidates unless a later authorized story allocates
            - Workbench / GPU / G7–G9 lanes remain NOT_RUN where not executed
            - No physical Electron Closure PASS invented from contracts alone
            """
        ),
        encoding="utf-8",
        newline="\n",
    )

    prepend_validation(
        "## RC9 Story 20 · EXECUTE gate close-out\n\n"
        "Stories 00–19 accepted. Story 20 close-out checklist complete. "
        "Scientific status remains EXPLORATORY / NOT CERTIFIED; "
        "RELEASE_QUALIFIED=false. No Canon/CURRENT/push.\n"
        "[Close-out](Integration/RC9_Story20_CLOSEOUT.md) · "
        "[Decision](Integration/Decisions/RC9_EXECUTE.json).\n"
    )

    # Optionally ✅-rename epic folder plan
    epic_done = EPIC.parent / "✅epic.plan.md"
    if not epic_done.exists():
        # keep epic.plan.md name stable for links; also write companion ✅ copy via rename only if policy wants
        # HARD GATE: when epic fully done, ✅-rename before stopping.
        EPIC.rename(epic_done)
        # update internal self-references is optional; many story plans link epic.plan.md — restore a stub pointer
        (EPIC.parent / "epic.plan.md").write_text(
            "# Moved\n\nThis epic plan was completed and renamed to "
            "[✅epic.plan.md](✅epic.plan.md).\n",
            encoding="utf-8",
            newline="\n",
        )

    run(
        [
            "git",
            "add",
            "--",
            "VALIDATION.md",
            "Integration/RC9_Story20_CLOSEOUT.md",
            "Verification/rc9_commit_stories.py",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅epic.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅epic.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story20_rc9_execute_gate.plan.md",
            ".cursor/plans/✅done/✅epic_rc9_electron_closure/✅story20_rc9_execute_gate.plan.md",
        ]
    )
    msg = (
        "Close RC9 EXECUTE gate after Stories 00–19 research contracts.\n\n"
        "- Accept continuum through T080 without inventing physical PASS.\n"
        "- Keep RELEASE_QUALIFIED=false; Canon/CURRENT/push excluded.\n"
    )
    run(["git", "commit", "-m", msg])
    run(["git", "log", "-1", "--format=%B"])


def main() -> None:
    import sys

    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which == "20":
        close_story20()
        return
    if which == "all":
        for num in [f"{i:02d}" for i in range(2, 20)]:
            commit_story(num)
        close_story20()
        return
    commit_story(which)


if __name__ == "__main__":
    main()
