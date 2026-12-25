---
name: Kwantitatieve torusbuisgeometrie
overview: Behoud algemene T056-linking en maak de resterende breedte- en bereikschattingen voor een vaste torusknoop expliciet.
todos:
  - id: quantitative-width
    content: Bewijs een expliciete veilige breedte voor de wond-ribbon en de benodigde homotopieën
    status: completed
  - id: metric-reach
    content: Onderbouw een kwantitatieve bereikgrens of concrete coherente buis voor de gekozen geometrie
    status: completed
isProject: true
---

# Story 03 · Kwantitatieve torusbuisgeometrie

[Epic](✅epic.plan.md) · [RC10 S2](../✅epic_rc10_electron_closure_proof/✅story02_general_torus_self_linking.plan.md) · [RC10 S3](../✅epic_rc10_electron_closure_proof/✅story03_energy_winding_poloidal_gear.plan.md) · [P2-buiscertificaten](../✅story02_torus_tubular_certificates.plan.md)

- [x] Bevries één positieve coprieme ((p,q))-keuze en stel een expliciete scheidings- of breedtegrens op. Hergebruik het algemene meridiaan- en self-linkingbewijs, inclusief even (q). Toon dat alle relevante pushoffs en homotopieën aan de gekozen grens voldoen.
- [x] Bewijs een metrische bereikgrens met unieke dichtstbijzijnde punten, of realiseer onder expliciete grenzen een concrete coherente buis voor T015. Registreer de twee resultaten afzonderlijk. Houd kwantitatieve breedte, buisinjectiviteit en metrisch bereik als aparte claims.

Acceptatie vraagt een toetsbare kwantitatieve grens of concrete realisatie voor de gekozen geometrie. [T056 algemene linking](../../../../SST/FiniteCore/TorusMeridionalLinking.lean) · [Bewijsregister](../../../../Integration/RC10_PROOF_OBLIGATION_QUEUE.json)

## Trace

- **Lean-module (gecompileerd met `-DwarningAsError=true`, `leanchecker` PASS, 21 publieke declaraties uitsluitend `∅` of `[propext, Classical.choice, Quot.sound]`):** [Verification/QuantitativeTorusGeometry.lean](../../../../Verification/QuantitativeTorusGeometry.lean) (SHA-256 `965775abd5dff6dd4b9463f3147b9e548c1fdc4b5bd69621016fdbdccca61d5f`), bevroren op `T(3, 2)` (even `q = 2`, `R₀ = 1`, `b = 77/500`).
- **Vier gescheiden claims:** metrisch bereik (`HasReachAtLeast` / `IsUniqueNearestPt` bij `28077/400000`), buischart (`J > 0` + globale injectiviteit bij `28077/400000`), constructieve veilige lintbreedte (`28077/400000`, even-`q` meridiaangap `1/8`, `SL = m - 6` voor alle `m : ℤ` en `ε ∈ Ioo 0 (28077/400000)`) en concrete `CoherentRibbon`-buis voor T015 (`aStar = 28077/800000`, `width = 28077/2400000`, `H = Γ²(m - 6)`).
- **Bewijsrapport & certificatie:** [Integration/STORY03_QUANTITATIVE_TORUS_GEOMETRY.md](../../../../Integration/STORY03_QUANTITATIVE_TORUS_GEOMETRY.md) · `G0–G6 PASS` (`121` kernelmodules, `1,900` declaraties, `170/170` Python-tests; `G7–G9`/Linux `NOT_RUN`), vastgelegd in [VALIDATION.md](../../../../VALIDATION.md).
