---
name: P3 Energie van de werkelijke windingssectoren
overview: Vergelijk dezelfde eindige-kerncarrier voor verschillende fasen via de ongeregulariseerde energie.
todos:
  - id: fixed-family
    content: Pin de werkelijke veldfamilie en dimensieloze sectorvergelijking
    status: pending
  - id: energy-law
    content: Bewijs de energie–windingrelatie en toets de voorwaarden van T053
    status: pending
  - id: compare
    content: Voer vooraf gespecificeerde controles en een sectorvergelijking uit
    status: pending
isProject: true
---

# Story P3 · Energie van de werkelijke windingssectoren

[Epic](epic.plan.md) · [Biot–Savart-energie](../../../SST/FiniteCore/BiotSavartKineticEnergy.lean) · [T046-quadratiek](../../../SST/FiniteCore/TwistClosure/AffineTwistEnergy.lean) · [T053-latticeminimum](../../../SST/FiniteCore/TwistClosure/IntegerTwistSector.lean)

## Doel

Bepaal wat de werkelijke energie `½ ∫ ‖u‖²` onderscheidt aan Ruban-windingssectoren bij vaste geometrie. `E/(Γ²L)` geeft de vergelijking in vaste dimensieloze eenheden, met `Γ ≠ 0` en een vooraf vastgelegde positieve lengteschaal `L`. Toets bij de start of het als voltooid gemarkeerde `PO-S1-KE-08` al een sectorvergelijking voor de concrete veldfamilie levert. De aangetroffen energie- en schaalstellingen geven alvast de normalisatie.

## Werk en acceptatie

- [ ] Gebruik één T061-carrier met gelijke `R₀,b,aStar`, radiaal profiel, circulatie en meetprotocol. Vergelijk eerst één vooraf gekozen fasefamilie, bijvoorbeeld de bestaande arclengthfase, met vaste `m`-waarden rond 0 en 6. Leg de conventies voor energie per eenheidsdichtheid, oriëntatie en fysieke dichtheid expliciet vast. Beschrijf de sectoren via T056/T061.
- [ ] Toets voor die fasefamilie of de werkelijke vorticiteit affien in `m` is, bijvoorbeeld via de afhankelijkheid van `χ′`. Leid in dat geval de affiene snelheid af via T015-lineariteit, bewijs de benodigde `L²`-integrabiliteit en identificeer de drie coëfficiënten van de energie, inclusief de kruisterm. Gebruik T053 pas nadat de kwadratische coëfficiënt strikt positief is, de toegelaten lattice is gerechtvaardigd en eventuele middenpuntgelijkheid is behandeld.
- [ ] Controleer ten minste de genormaliseerde schaalwet, de nulcirculatiecontrole buiten de gedeelde normalisatie en de reproduceerbaarheid over vooraf gekozen resoluties. Gebruik voor numerieke ordening van sectoren foutintervallen voor lokale integratie en de buitenstaart. Een rangorde telt alleen tussen gescheiden intervallen. Bij overlap blijft de vergelijking van die sectoren open. Houd de puur topologische nul-linkingsector apart van het energieminimum.

Lever een exacte Lean-wet met haar hypotheses of een begrensde vergelijking met een concreet resterend lemma. De conclusie van deze story gaat over de energie van de gekozen profielklasse. P4 beoordeelt of een energiecriterium tot Euler-dynamica leidt.

Trace · `PO-S1-KE-07`, `PO-S1-KE-08`, `PO-S3-H-T23` · profiel en uitvoering pending.
