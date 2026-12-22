---
name: Open Obligations Priority
overview: "Prioriteringstranche COMPLETE. P0 inventaris + P1 discrete BEM uitgevoerd; P2 T035 partial; P3–P5 backlog blijft open (G7/G9 NOT_RUN)."
todos:
  - id: write-priority-plan
    content: Write open_obligations_priority.plan.md under SST-Lean/.cursor/plans/
    status: completed
  - id: update-roadmap-backlog
    content: Align ROADMAP.md and LegacyTrefoilRecovery.md Phase-2 backlog with P0-P5 order
    status: completed
  - id: start-p0-inventory-spec
    content: Specify IndependentMassProvenance.json schema fields for Gamma/v/E provenance inventory
    status: completed
  - id: p0-inventory-filled
    content: Fill IndependentMassProvenance.json paths/digests (independent_route_ready remains false)
    status: completed
  - id: p1-discrete-bem
    content: Execute discrete trefoil/BEM CPU campaign; artifacts under Integration/P1_*
    status: completed
  - id: p2-remainder-derivative
    content: "T035 |R'| hard-cutoff / smoothed bound for continuum stationarity near 1/(2π)"
    status: pending
  - id: p3-tubular-exterior
    content: Tubular exterior Green/DtN + knot-complement spectrum inputs (T026/T028)
    status: pending
  - id: p4-topology-remainder
    content: General T012 fiber degree + T014 uniform seam remainder
    status: pending
  - id: p5-evidence-gates
    content: G7 independent review; G8 parity as standard gate; G9 after independent inputs
    status: pending
isProject: false
---

# Prioritering open obligations

> **Status (2026-12-21 audit):** Prioritering zelf + P0 inventaris + P1 campagne zijn gedaan.
> Duplicate closed sketch: [✅open_obligations_priority_78453686.plan.md](✅done/✅open_obligations_priority_78453686.plan.md).
> Live backlog mirror: [`ROADMAP.md` § Open obligations backlog](../../ROADMAP.md).

## Doel

Zet de open punten na T001–T033 in een vaste uitvoervolgorde. Criterum: wat blokkeert absolute claims (`a_*`, massa, `N_RT`) het hardst, en wat kan daarna Lean of Workbench concreet leveren.

```mermaid
flowchart TD
  P0["P0 Provenance inventory Gamma v E"] --> P1["P1 Discrete BEM trefoil campaign"]
  P1 --> T034["T034 minimizer shift from |R|"]
  P1 --> T036["T036 Ruban geometry cert"]
  P1 --> T035["T035 / P2 |R'| package"]
  T035 --> T024c["Continuum stationarity near 1/(2pi)"]
  T034 --> T024m["Near 1/(2pi) for global minimizers"]
  T037["T037 FineStructure alpha audit"] --> G5b["Reject calibrated v_star / r_c / Gamma_0"]
  P1 --> P3["P3 Knot exterior / Phase B blocked"]
  P0 --> T033n["T033 numerical mass interval"]
  P3 --> T028n["T028 N_RT certification"]
  T033n --> G9["G9 empirical route"]
```

## Prioriteit — voortgang

- [x] Prioriteitenplan vastgelegd (`write-priority-plan`)
- [x] P0–P5-volgorde opgenomen in ROADMAP en LegacyTrefoilRecovery (`update-roadmap-backlog`)

### P0 — Provenance-inventaris `Γ`, `v`, `E`
- [x] Schema voor de herkomst van `Γ`, `v` en `E` vastgelegd (`start-p0-inventory-spec`)
- [x] Machine-leesbare inventaris [`Integration/IndependentMassProvenance.json`](../../Integration/IndependentMassProvenance.json)
- [x] Gekoppeld aan IndependentMassScale / ElectronMassDependencies
- [ ] `independent_route_ready=true` (blijft false tot echte onafhankelijke `Γ`,`v`,`E`)

### P1 — Discrete trefoil / BEM-campagne
- [x] CPU-referentiecampagne + artifacts (`Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs*`)
- [x] `A`-fit / remainder proxies / `L_cert`/`M_max` gerapporteerd zonder `N_RT`-promotie

### P2 → T035 — Remainder-afgeleide-grens
- [x] T034 minimizer-route uit uniforme `|R|`
- [x] T035 conditionele `|R'|`-packages / envelope
- [ ] Concrete uniforme hard-cutoff / smoothed `|∂_a R|`-grens (P2 rest)

### P3 — Glad buis-exterieur + knoopspectrum
- [ ] Tubular exterior Green-identiteit zonder losse boundary-hypotheses
- [ ] Concrete knoopspectrum-inputs voor T026/T028

### P4 — Topologische rest
- [ ] Algemene T012 regular-fiber graadformule
- [ ] Uniforme T014-seam remainder

### P5 — Evidence gates
- [ ] G7 independent review
- [x] G8-suite v0.1.0 uitgevoerd voor T002, T006 en T007 ([resultaat](../../Verification/WorkbenchParityResult-v0.1.0.json))
- [ ] G8 Workbench-pariteit als gate voor de huidige release
- [ ] G9 empirische route (na onafhankelijke P0+P1 inputs)

## Bewuste niet-doelen

- Geen PhysLean/SciLean/Cadabra-integratie
- Geen claim dat T027–T033 fysisch gesloten zijn
- Geen overschrijven van historische VALIDATION-runs
