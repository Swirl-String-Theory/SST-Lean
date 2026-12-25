---
name: P3 Energie van de werkelijke windingssectoren
overview: Vergelijk dezelfde eindige-kerncarrier voor verschillende fasen via de ongeregulariseerde energie.
todos:
  - id: fixed-family
    content: Pin de werkelijke veldfamilie en dimensieloze sectorvergelijking
    status: completed
  - id: energy-law
    content: Bewijs de energie–windingrelatie en toets de voorwaarden van T053
    status: completed
  - id: compare
    content: Voer vooraf gespecificeerde controles en een sectorvergelijking uit
    status: completed
isProject: true
---

# Story P3 · Energie van de werkelijke windingssectoren

[Epic](✅epic_rc10_ruban_dynamical_selection/✅epic.plan.md) · [Biot–Savart-energie](../../../SST/FiniteCore/BiotSavartKineticEnergy.lean) · [T046-quadratiek](../../../SST/FiniteCore/TwistClosure/AffineTwistEnergy.lean) · [T053-latticeminimum](../../../SST/FiniteCore/TwistClosure/IntegerTwistSector.lean)

## Doel

Bepaal wat de werkelijke energie `½ ∫ ‖u‖²` onderscheidt aan Ruban-windingssectoren bij vaste geometrie. `E/(Γ²L)` geeft de vergelijking in vaste dimensieloze eenheden, met `Γ ≠ 0` en een vooraf vastgelegde positieve lengteschaal `L`. Toets bij de start of het als voltooid gemarkeerde `PO-S1-KE-08` al een sectorvergelijking voor de concrete veldfamilie levert. De aangetroffen energie- en schaalstellingen geven alvast de normalisatie.

## Werk en acceptatie

- [x] Gebruik één T061-carrier met gelijke `R₀,b,aStar`, radiaal profiel, circulatie en meetprotocol. Vergelijk eerst één vooraf gekozen fasefamilie, bijvoorbeeld de bestaande arclengthfase, met vaste `m`-waarden rond 0 en 6. Leg de conventies voor energie per eenheidsdichtheid, oriëntatie en fysieke dichtheid expliciet vast. Beschrijf de sectoren via T056/T061.
- [x] Toets voor die fasefamilie of de werkelijke vorticiteit affien in `m` is, bijvoorbeeld via de afhankelijkheid van `χ′`. Leid in dat geval de affiene snelheid af via T015-lineariteit, bewijs de benodigde `L²`-integrabiliteit en identificeer de drie coëfficiënten van de energie, inclusief de kruisterm. Gebruik T053 pas nadat de kwadratische coëfficiënt strikt positief is, de toegelaten lattice is gerechtvaardigd en eventuele middenpuntgelijkheid is behandeld.
- [x] Controleer ten minste de genormaliseerde schaalwet, de nulcirculatiecontrole buiten de gedeelde normalisatie en de reproduceerbaarheid over vooraf gekozen resoluties. Gebruik voor numerieke ordening van sectoren foutintervallen voor lokale integratie en de buitenstaart. Een rangorde telt alleen tussen gescheiden intervallen. Bij overlap blijft de vergelijking van die sectoren open. Houd de puur topologische nul-linkingsector apart van het energieminimum.

Lever een exacte Lean-wet met haar hypotheses of een begrensde vergelijking met een concreet resterend lemma. De conclusie van deze story gaat over de energie van de gekozen profielklasse. P4 beoordeelt of een energiecriterium tot Euler-dynamica leidt.

## Trace

`PO-S1-KE-07`, `PO-S1-KE-08`, `PO-S3-H-T23`, `PO-RC10-P3` · **VOLTOOID**:
- **Lean-bewijs (`T015` + `T046` + `T053` + `T056`):** `lake env lean -DwarningAsError=true Verification/WindingEnergyBridge.lean` **PASS** (SHA-256 `4E4AF2AE2960FA6DF9DF29AC4539DAA1536B776D47A13191FE59254753FAD5EC`; 6 endpoints uitsluitend `[propext, Classical.choice, Quot.sound]`): `integrable_biotSavartCrossEnergy`, `biotSavart_affine_kineticEnergy`, `biotSavart_affine_energy_increment`, `biotSavart_affine_unique_int_minimizer`, `energy_minimizer_eq_pq_iff` en `zero_circulation_energy_control`.
- **Directe `ΔE(m)`-sectorvergelijking (`Verification/rc10_p3_winding_diff.mjs`, SHA-256 `9A94D587...` → `Integration/RC10_P3_WINDING_DIFF.json`, SHA-256 `4971A361...`):** 3-staps resolutieladder (`64×4×6 → 96×5×8 → 128×6×10`) geeft `c₁ ∈ [-0.000744, -0.000486] < 0`, `E₁ ∈ [+0.0000399, +0.0000856] > 0`, en scheidt sectoren `m = 3, 4, 5` strikt onder `m = 0` (`ΔE(3) ∈ [-0.001874, -0.000689]`, `ΔE(4) ∈ [-0.002339, -0.000576]`, `ΔE(5) ∈ [-0.002724, -0.000292] < 0`), met `m* ∈ [2.84, 9.32]` (overlap rond `m = 5..6` eerlijk open gelaten).
- **3-ensemble vergelijking:** [RC10_P3_ENERGY_ORDERING.md](../../../Integration/RC10_P3_ENERGY_ORDERING.md) (`fixed-radius`, `fixed-length` en `helicity-normalized`).
