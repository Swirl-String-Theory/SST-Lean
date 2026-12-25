---
name: Story 1 RC7-P1 Geometric covariance
overview: Complete actual Fréchet acceptance for G_chi / G_-chi and chain-rule differential covariance. Preserve landed map identities and matrix det=1. Distinguish matrix det from HasFDerivAt.
todos:
  - id: define-g-chi
    content: Define G_chi and rotated-frame tubular map Phi_chi
    status: completed
  - id: map-identity
    content: Prove Phi_chi ∘ G_chi = Phi
    status: completed
  - id: matrix-det
    content: Derive DG_chi coefficient matrix (incl. chi') and prove matrix det=1
    status: completed
  - id: angular-map-identity
    content: Angular map identity Phi_chi ∘ G_chi = Phi for angular winding phase
    status: completed
  - id: arclength-map-identity
    content: Arclength map identity for equal-arclength winding phase
    status: completed
  - id: g-inverse
    content: Prove G_chi inverse = G_minus_chi; derive Phi_chi = Phi ∘ G_minus_chi
    status: completed
  - id: cont-diff-g
    content: ContDiff of G_chi when ContDiff chi (prerequisite for HasFDerivAt)
    status: completed
  - id: scalar-UV
    content: "Define U,V; prove scalar Frechet DU/DV formulas separately"
    status: completed
  - id: has-fderiv-g
    content: Combine DU/DV + ht into HasFDerivAt = rubanCoordRotationCLM (and G_minus_chi)
    status: completed
  - id: chain-rule
    content: Prove D(Phi_chi)(G_chi p) ∘ DG_chi p = D(Phi) p via Phi_chi = Phi ∘ G_minus_chi
    status: completed
  - id: det-to-volume
    content: Connect matrix det to actual fderiv / oriented volume Jacobian (=1)
    status: completed
  - id: angular-diff-cov
    content: Angular differential covariance
    status: completed
  - id: arclength-diff-cov
    content: Arclength differential covariance via existing rubanArclengthWindingPhase_contDiff
    status: completed
isProject: true
---

# Story 1 — RC7-P1 Geometric covariance prerequisite

Parent: [epic.plan.md](✅epic.plan.md).

**Status: ACCEPTED** — proof ledger [`Integration/RC7_Story1.json`](../../../../Integration/RC7_Story1.json).

## Preserved / landed work (`RubanTubularCovariance.lean`)

| Declaration | Status |
|---|---|
| `rubanCoordRotation` / `rubanTubularMapRotated` | landed |
| `rubanTubularMapRotated_comp_coordRotation` | landed |
| angular / arclength **map** identities | landed |
| `rubanCoordRotationCLM` / matrix + **matrix** `det = 1` | landed |
| `rubanCoordRotation_left_inverse` / `right_inverse` (`G_{-χ}`) | landed |
| `rubanTubularMapRotated_eq_comp_coordRotation_neg` (`Φ_χ = Φ ∘ G_{-χ}`) | landed |
| `rubanCoordRotation_contDiff` | landed |
| scalar `U`/`V` + `DU`/`DV` + `CLM_eq_UV` | landed |
| `HasFDerivAt G_χ` / `G_{-χ}` = CLM | landed |
| volume bridge (matrix det ∧ fderiv=CLM) | landed |
| chain rule `DΦ_χ(G_χ p) ∘ DG_χ p = DΦ p` | landed |
| angular differential covariance | landed |
| arclength differential covariance | landed (reuses `rubanArclengthWindingPhase_contDiff`) |

**Distinguish:** matrix determinant theorem ≠ Fréchet derivative theorem.

## Correct dependency

Analytic ContDiff of `rubanArclengthWindingPhase` already exists in RC6.5.2
(`RubanTwistedRibbon.lean`). P2 is a **numerical** `chi_arc` correction only —
not a prerequisite for P1 arclength differential covariance.

Order remains: **P1 → P2 → V0–V2** (no P1↔P2 cycle).

## Axiom audit (endpoint)

`rubanTubularMapRotated_fderiv_comp_coordRotation_arclength` depends only on
`propext`, `Classical.choice`, `Quot.sound` (allowlist).

## Constraints

- Reuse existing ContDiff; do not redefine analytic arclength phase
- Do not reopen reach / linking / smooth-inverse proofs
- Passive ≠ active framing; tube-image equality ⇏ vorticity equality
- No new theorem families; register under `SST_T036`
