---
name: T024 Target-Free Radius
overview: "Formaliseer en bewijs in Lean SST_T024: in het contactvrije Option B-asymptotische model is de dimensieloze stationaire radius y_* = a v / |Γ| gelijk aan 1/(2π), met A = 1/(4π) uit T023 en de T019-kernecoëfficiënt, zonder elektronmassa. Koppel aannames en root-verschuivingen aan T019–T023."
todos:
  - id: lean-t024
    content: Add SST/FiniteCore/TargetFreeRadius.lean with dimensionless 1/(2π) theorems, shifts, and SST.lean import
    status: pending
  - id: boundary-smoke
    content: Add BoundarySmoke examples for target-free dimensionless root
    status: pending
  - id: registry-docs
    content: Register SST_T024 and update README, ROADMAP, LegacyTrefoilRecovery, VALIDATION
    status: pending
  - id: certify
    content: Run certify.py / lake build and record results in VALIDATION.md
    status: pending
isProject: false
---

# T024 Target-Free Radius Closure

## Baseline

Recente certificatie in [VALIDATION.md](VALIDATION.md) toont T019–T023 als geslaagd; T024 bestaat nog niet in Lean of [THEOREM_REGISTRY.json](THEOREM_REGISTRY.json). Na implementatie: `python -B Verification/certify.py` (of `scripts\certify.cmd`) en resultaten in `VALIDATION.md` vastleggen. G7–G9 blijven `NOT_RUN` tenzij apart aangevraagd.

## Claim (concrete keuze)

Bewijs **alleen** de contactvrije asymptotische specialisatie van het T019/T020-scalarmodel:

\[
y = \frac{a v}{|\Gamma|},\qquad
E_{\mathrm{norm}}(y)= A(\log\ell-\log y)+B+\frac{\pi}{2} y^2
\]

met **`A = 1/(4π)`**, **`B = 0`**, geen contactterm. Dan is de unieke positieve stationaire/minimale `y_*` gelijk aan **`1/(2π)`**.

Dit volgt direct uit bestaande bouwstenen:

- T019/T020: [`dimensionlessRadius_stationaryRadius`](SST/FiniteCore/RadiusReduction.lean) geeft `y_* = √(A/π)`
- T023: [`normalizedEnergy_log_coefficient`](SST/FiniteCore/BiotSavartAsymptotics.lean) rechtvaardigt continuum-`A → 1/(4π)` (en [`radiusEnergy_exterior_error`](SST/FiniteCore/BiotSavartAsymptotics.lean) vergelijkt al bij `A = 1/(4π), B = 0`)
- Kernterm: [`shellKineticEnergy_core`](SST/FiniteCore/RadiusReduction.lean) / [`normalizedEnergy`](SST/FiniteCore/ContactBarrier.lean) rechtvaardigt de coëfficiënt `π/2` in `y`

**Niet** in deze tranche: stationariteit van de volle continuum-energie inclusief remainder-afgeleide (open in T023). Absolute straal `a_*` zonder onafhankelijke `Γ` en `v` evenmin.

```mermaid
flowchart LR
  T019["T019 shell + core"] --> T020["T020 y_star = sqrt(A/pi)"]
  T023["T023 A to 1/(4pi)"] --> T024["T024 y_star = 1/(2pi)"]
  T020 --> T024
  T021["T021 contact"] --> Shift["root strictly below"]
  T022["T022 shift-free"] --> Shift
  T024 --> Shift
```

## Lean-implementatie

Nieuw modulebestand [`SST/FiniteCore/TargetFreeRadius.lean`](SST/FiniteCore/TargetFreeRadius.lean), geïmporteerd vanuit [`SST.lean`](SST.lean) (na de bestaande FiniteCore-imports). Het module importeert `RadiusReduction` (en daarmee ContactBarrier/EnergyFunctional); T023-koppeling via hypotheses/registry, niet via een zware Biot–Savart-afhankelijkheid voor het algebraïsche kernbewijs.

Voorgestelde declarations (namen stabiel voor de registry):

1. **`optionB_logCoefficient`** — `def` of lemma-constante `1/(4 * Real.pi)` als Option B / continuum-logcoëfficiënt.
2. **`normalizedEnergy_stationary`** — voor `A > 0`, uniek positief stationair punt van `normalizedEnergy A B ell` is `√(A/π)` (via normalisatie [`radiusEnergy_normalization`](SST/FiniteCore/ContactBarrier.lean) of directe afgeleide; hergebruik T020-convexiteit).
3. **`targetFree_dimensionless_stationary`** — specialisatie: bij `A = 1/(4π)` geldt `√(A/π) = 1/(2π)`.
4. **`dimensionlessRadius_targetFree`** —  
   `dimensionlessRadius Γ v (stationaryRadius Γ (1/(4*π)) v) = 1/(2*π)`  
   onder `Γ ≠ 0`, `v > 0` (geen `m_e`, geen T002-referentiestraal).
5. **`targetFree_stationaryRadius`** — dimensionale vorm `a_* = |Γ| / (v * 2π)` onder dezelfde A-hypothese.
6. **Root-verschuivingen (link T021/T022):**
   - `contact_stationary_lt_targetFree`: bij positieve contactsterkte en `A = 1/(4π)` ligt het genormaliseerde contactminimum strikt onder `1/(2π)` (specialisatie van [`contactEnergy_stationary_lt_contactFree`](SST/FiniteCore/ContactBarrier.lean)).
   - Korte stelling of commentaar+lemma: closed cutoff `min(a_*, R)` en open cutoff-haalbaarheid zoals T020; T022 shift-free bij anker `1/(2π)` behoudt het contactvrije minimum wanneer dat anker toelaatbaar is.
7. **Provenance-afbakening:** lemma of registry-assumption dat de dimensieloze claim alleen `Γ`, `v`, `A` gebruikt; absolute `a` vereist onafhankelijke `Γ`/`v`-bronnen (T033 blijft open). Geen Canon-`r_c`/`m_e` in hypotheses van de T024-kernstellingen. Contrasteer expliciet met bestaande [`stationaryRadius_eq_reference_iff`](SST/FiniteCore/EnergyFunctional.lean) (T002-referentieroute).

Boundary-smoke in [`Verification/BoundarySmoke.lean`](Verification/BoundarySmoke.lean): numeriek voorbeeld `dimensionlessRadius_targetFree` (bijv. `Γ = -2`, `v = 1` → `a_* = 1/π`, dimensieloos `1/(2π)`).

## Registry, docs, aannames

Voeg **`SST_T024`** in [THEOREM_REGISTRY.json](THEOREM_REGISTRY.json) in tussen T023 en T025:

- `formal_proof_status`: `VERIFIED` na geslaagde build/audit
- `physical_applicability`: `CONDITIONAL`
- `provenance_independence`: iets in de trant van `ABSENT_FROM_DECLARED_ROUTE` / documenteer dat de dimensieloze root geen elektronmassa-input heeft; absolute radius blijft afhankelijk van `Γ`,`v`
- `declarations`: alle nieuwe Lean-namen hierboven
- `related_theorems`: `SST_T019` … `SST_T023`
- `assumptions` (expliciet):
  - T019-shell: vaste `ρ,L,Γ,v`, kern met constante mean-square speed → kerncoëfficiënt `π/2`
  - Contactvrij: geen contactpenalty; offset `B` irrelevant voor stationariteit
  - Continuum/Option B: logcoëfficiënt `A = 1/(4π)` zoals T023 in de asymptotische limiet (of als modelinput gerechtvaardigd door T023)
  - Alleen `a` (of `y`) varieert; `Γ` en `v` vast en onafhankelijk van `m_e` in deze verklaring
- `unresolved_obligations`:
  - Remainder-afgeleide voor stationariteit van de volle continuum-energie (van T023)
  - Discrete trefoil-fit / geometrieconstanten
  - Onafhankelijke numerieke `Γ`,`v` vóór absolute-radiusclaim (richting T033)

Documentatie-updates (repo-stijl, Engels):

- [README.md](README.md): bullet **SST_T024** tussen T023 en T025
- [ROADMAP.md](ROADMAP.md): T024 van Phase-2-pointer naar korte verified-status + open remainder-plicht
- [Integration/LegacyTrefoilRecovery.md](Integration/LegacyTrefoilRecovery.md): sectie T024 met aannames, bewijsroute T019→T020→T023→T024, en wat contact/cutoff/remainder doen met de root
- [VALIDATION.md](VALIDATION.md): cert-runresultaat na `certify.py`

## Certificatie

1. `lake build SST` en BoundarySmoke (waarschuwingen als errors, zoals bestaande gate)
2. `python -B Verification/certify.py` — G0 registry, kernel replay, axiom audit over nieuwe declarations
3. Eventuele lichte uitbreiding van [Verification/test_certification.py](Verification/test_certification.py) alleen als metadata-regressies dat eisen; nieuwe Lean-functies krijgen BoundarySmoke-voorbeelden als “tests”

## Bewuste niet-doelen

- Geen T012–T018 of heliciteitsidentiteit in deze tranche
- Geen bewijs dat continuum-`E_norm(a)+R(a)` exact bij `1/(2π)` stationair is
- Geen elektronmassa-closure of Canon-`r_c`-identificatie als deel van T024
