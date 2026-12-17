---
name: Story 18 Lean L01-L11 Candidates
overview: EC §9.7 symbolic lemma candidates L01–L11; algebra/provenance first; registry writes only when this story’s acceptance requires them under whole-epic RC9 EXECUTE.
todos:
  - id: lemma-table
    content: Freeze L01–L11 statements and statuses from EC §9.7
    status: completed
  - id: auth-gate
    content: Registry entries only when acceptance requires; prefer existing families; no duplicates
    status: completed
isProject: true
---

# Story 18 — Lean L01–L11 candidates

Parent: [✅epic.plan.md](✅epic.plan.md). EC §9.7.

## Goal

Track formal lemma candidates that support Trefoil Closure / provenance algebra without treating them as physical Electron Closure.

## Target / Refs

- EC §9.7 table L01–L11
- SST-Lean toolchain pins; no sorry/admit in released theorems
- May support Stories 6, 13, 14

## T-IDs covered

None of T054–T080 directly; optional future small IDs only when this story’s acceptance requires allocation under whole-epic RC9 EXECUTE (prefer existing families when possible).

## Candidates (summary)

| ID | Name | Role |
|----|------|------|
| L01 | circulation_radius_identity | Algebra Γ = 2π r v |
| L02 | closure_target_identity | Algebraic identity; not dynamics |
| L03 | alpha_proxy_circular | v = α c / 2 ⇒ 2v/c = α |
| L04 | horn_action_identity | Conditional J_proxy = ħ |
| L05 | ropelength_scale_and_bound | Geometric COND |
| L06 | generalized_spectrum_positive | Finite-dim Rayleigh |
| L07 | pair_subtraction_self_zero | Spectral algebra |
| L08 | target_free_eval | Provenance model COND |
| L09 | inverse_error_relation | δ_α ↔ δ_y algebra |
| L10 | normalization_b2 | HYP/OPEN analysis |
| L11 | electromagnetic_bridge | HYP/OPEN; needs D7 physics |

## Work

- [x] Prioritize L01–L04, L07–L09 after specification freeze
- [x] L05–L06 next; L10–L11 wait on physical derivation
- [x] Print-axioms / lake build policy on EXECUTE
- [x] Rational interval certificates for finite matrix claims — not unbounded float tolerances as exact proof

## Acceptance

- Lemma list preserved with OPEN/COND/HYP labels
- No registry write unless this story’s acceptance requires allocation under whole-epic RC9 EXECUTE

## Non-goals

- Implementing all lemmas in this planning tranche
- Physical promotion from formal algebra

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
