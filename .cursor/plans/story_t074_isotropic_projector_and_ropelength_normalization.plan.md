---
name: T074 Isotropic Projector and Ropelength Normalization
overview: "Bewijs het isotrope tweede bolmoment en verbind de oppervlakte-integraal expliciet met de diameterconventie van T036 en T074."
todos:
  - id: sphere-measure
    content: Construeer de bolmaat en bewijs massa en invariantie onder de benodigde symmetrieën
    status: pending
  - id: projector-moment
    content: Bewijs het tweede moment, de projectorgemiddelden en de afhankelijkheid van de maatmassa
    status: pending
  - id: ropelength-conversion
    content: Bewijs de straal-diameteromzetting en maak de T074- en Route-B-specialisatie expliciet
    status: pending
  - id: register-and-verify
    content: Registreer de declaraties, voer de Lean- en certificeringsgates uit en werk de trace bij
    status: pending
isProject: true
---

# Story T074 · Isotrope projector en ropelength-normalisatie

Vervolg op **T074 / L05**. De story gebruikt de bestaande diameterconventie van **T036** en de voorwaardelijke Route-B-gelijkheid van **T043–T045**. [T074-bron](../../SST/ElectronClosure/IndependentFineStructure.lean) · [T036-geometrie](../../SST/FiniteCore/RubanGeometry.lean) · [T074-ledger](../../Integration/T074_INDEPENDENT_FINE_STRUCTURE.md) · [RC9 Story 14](✅done/✅epic_rc9_electron_closure/✅story14_t071_t074_em.plan.md)

## Bron en doel

Omar Iskandarani, *Angular-Projector Normalization and Finite-Core Energetics of Tight Knotted Vortex Tubes*, manuscript v0.2.0, 2 augustus 2026. Gebruik §II, vergelijking (2), en §III, propositie 1 en vergelijkingen (3)–(11). De lokale PDF heeft SHA-256 `d86f8899afc5377a09645196859759b8c16d302e1249d422f02f38b8198efa61`.

De story levert een meetkundige stelling op de eenheidsbol en een exacte koppeling aan de dimensionloze T074-proxy. Voor de fysieke lijncoëfficiënt blijven de spectrale weging en bronnormalisatie open. De fysische identificatie met `α⁻¹` blijft de bestaande verplichting van D7/D9.

## Bewijs van de projectorstelling

Neem `E = EuclideanSpace ℝ (Fin 3)` en `S² = Metric.sphere (0 : E) 1`. Voor een eenheidsvector `k ∈ S²` werkt de orthogonale projector op `k⊥` als `Pₖ(t) = t − ⟪t,k⟫ k`. Inderdaad, `⟪Pₖ(t),k⟫ = 0` en `t − Pₖ(t) = ⟪t,k⟫ k`. Dus `⟪t,Pₖ(t)⟫ = ‖t‖² − ⟪t,k⟫²`.

1. Neem `σ = (volume : Measure E).toSphere`. Mathlib geeft `σ(S²) = 3 · volume(B(0,1)) = 4π` via `Measure.toSphere_real_apply_univ` en `EuclideanSpace.volume_ball_fin_three`. Een lineaire isometrie bewaart het Lebesguevolume en stuurt de radiale kegel boven een boldeel naar de kegel boven het beeld van dat deel. Met `Measure.toSphere_apply'` volgt dat de geïnduceerde afbeelding van de bol `σ` bewaart. Dit geldt in het bijzonder voor een tekenwisseling van één coördinaat en voor een coördinaatverwisseling. Normaliseer met `ν = (4π)⁻¹ • σ` en bewijs `ν(S²) = 1` met dezelfde invarianties.
2. Schrijf `Mᵢⱼ = ∫ kᵢ kⱼ dμ(k)` voor een eindige bolmaat `μ` met die invarianties en totale massa `m = μ.real univ`. De coördinaatproducten zijn continu en begrensd op de bol en dus integreerbaar. Voor `i ≠ j` geeft de tekenwisseling van coördinaat `i` de gelijkheid `Mᵢⱼ = −Mᵢⱼ`, dus `Mᵢⱼ = 0`. Coördinaatverwisselingen maken alle `Mᵢᵢ` gelijk. Omdat `∑ᵢ kᵢ² = 1` op de bol, is `∑ᵢ Mᵢᵢ = m` en dus `Mᵢᵢ = m/3`.
3. Expandeer het kwadraat van het inproduct in coördinaten. Uit het tweede moment volgt `∫ ⟪t,k⟫² dμ(k) = (m/3) ‖t‖²` en daarmee `∫ ⟪t,Pₖ(t)⟫ dμ(k) = (2m/3) ‖t‖²`. Voor `‖t‖ = 1` geeft dit `2/3` onder `ν` en `8π/3` onder `σ`. Voor `μ = CΩ • ν` met `0 ≤ CΩ` is de integraal `2CΩ/3`.

De algemene momentlemma's mogen de genoemde invarianties als eigenschappen van een abstracte maat aannemen. De eindstellingen voor `σ` en `ν` moeten de concrete maat en haar bewezen invarianties gebruiken. De gelijke diagonale momenten en de waarden `2/3` en `8π/3` zijn uitkomsten van het bewijs.

Voorgestelde Lean-eindpunten in `SST/FiniteCore/IsotropicProjector.lean`

| Declaratie | Uitspraak |
|---|---|
| `sphereAreaMeasure_real_univ` | De concrete oppervlaktemaat op `S²` heeft reële massa `4π`. |
| `sphereAreaMeasure_secondMoment` | Het coördinaatmoment onder de oppervlaktemaat is `(4π/3) · δᵢⱼ`. |
| `transverseProjector_surfaceIntegral` | Voor elke eenheidstangent is de integraal onder `σ` gelijk aan `8π/3`. |
| `transverseProjector_probabilityMean` | Voor elke eenheidstangent is het gemiddelde onder `ν` gelijk aan `2/3`. |
| `transverseProjector_scaledProbabilityIntegral` | De integraal onder `CΩ • ν` is `2CΩ/3` voor een eenheidstangent en `CΩ ≥ 0`. |

Gebruik de Mathlib-constructies uit `MeasureTheory.Constructions.HaarToSphere`, `MeasureTheory.Measure.Haar.InnerProductSpace` en `MeasureTheory.Measure.Lebesgue.VolumeOfBalls`. Hergebruik `LinearIsometryEquiv.measurePreserving` en de coördinaatisometrieën op `PiLp`. Een klein lokaal lemma voor de geïnduceerde bolafbeelding kan de kegelredenering isoleren.

## Omzetting in T074

Neem fysieke lengte `ℓ > 0` en buisstraal `a > 0`. Hergebruik `geometricThickness a = 2*a` en `diameterNormalizedCertifiedLength ℓ a = ℓ/(2*a)` uit T036. Schrijf `Rₐ = ℓ/a` en `L_D = diameterNormalizedCertifiedLength ℓ a`. Dan volgt door deling door het product `2*a` exact `L_D = Rₐ/2` en `Rₐ = 2*L_D`.

Voor `G = geometricLeadingAlphaInv` geldt daardoor

```text
G(L_D) = (8π/3) · L_D = (4π/3) · Rₐ
G(Rₐ)  = 2 · G(L_D).
```

De eerste identiteit schrijft dezelfde diameterproxy in de straalconventie. De tweede geeft het exacte effect van het gebruiken van `Rₐ` als directe invoer bij de coëfficiënt `8π/3`. Met `L_D > 0` geven de twee invullingen verschillende uitkomsten.

Voeg in `IndependentFineStructure.lean` drie expliciete eindpunten toe, met deze namen als voorstel.

| Declaratie | Uitspraak |
|---|---|
| `diameterNormalizedCertifiedLength_eq_half_radiusNormalized` | T036 levert `L_D = Rₐ/2` voor `a > 0`. |
| `geometricLeadingAlphaInv_diameter_eq_radius_form` | Bewijs beide proxy-identiteiten en geef het onderscheid bij positieve lengte en straal. |
| `diameterNormalized_projector_routeB_link` | Verbind de oppervlakte-integraal maal `L_D` met `G(L_D)` en specialiseer de bestaande Route-B-gelijkheid op `L = L_D`, `M > 0`, `fourSectorPressureWork = 16π/3` en `ΔF = 0`. |

Voor de laatste stap geeft de projectorstelling bij maatmassa `CΩ` de lengtebijdrage `(2CΩ/3)*L_D`. De kansmaat en de oppervlaktemaat leveren bij dezelfde positieve `L_D` verschillende bijdragen. Het model bepaalt welke maatmassa bij zijn respons hoort. Hergebruik de T036-schaalinvariantie voor simultane positieve schaling van `ℓ` en `a`. Het bestaande statement `ropelength_leading_scale_and_routeB_link` blijft beschikbaar voor bestaande aanroepen. Maak in de docstrings duidelijk dat zijn generieke schaalidentiteit op `Length / a` en zijn Route-B-specialisatie twee verschillende onderdelen van de conjunctie zijn.

## Werk en acceptatie

- [ ] `sphere-measure` · Leg de huidige T074-statements vast. Construeer `σ` en `ν` met massa `4π` respectievelijk `1`. Bewijs maatbehoud op de werkelijke bol voor tekenwisselingen en coördinaatverwisselingen.
- [ ] `projector-moment` · Lean controleert het tweede moment, de oppervlakte-integraal, het genormaliseerde gemiddelde en de algemene schaling met `CΩ`. De eindpunten werken voor iedere eenheidstangent.
- [ ] `ropelength-conversion` · Lean controleert voor positieve `ℓ,a` de factor twee en de equivalente straalformule met `4π/3`. De Route-B-specialisatie gebruikt aantoonbaar de T036-diameterlengte en behoudt de oorspronkelijke hypotheses. Het onderscheid tussen de twee maatnormalisaties wordt met een exacte ongelijkheid gecontroleerd. De modelstatus van de vier T045-contracten en de open identificatieverplichting blijven zichtbaar.
- [ ] `register-and-verify` · Importeer de productiemodule via de T074-bron en de bestaande `SST.lean`-ingang. Voeg de definitieve namen, scope en relevante aannames onder `SST_T074` toe aan `THEOREM_REGISTRY.json` en werk het T074-ledger bij. Scheid de zuiver meetkundige identiteiten van de voorwaardelijke Route-B-specialisatie. Voer de gerichte build en certificering uit en leg de resultaten vast in `VALIDATION.md` en de trace.

Voer bij implementatie op de gepinde toolchain uit.

```powershell
lake build SST.FiniteCore.IsotropicProjector SST.ElectronClosure.IndependentFineStructure
lake env lean -DwarningAsError=true Verification/AxiomAudit.lean
python -B Verification/certify.py --report .lake/certification/t074-angular-projector/CERTIFICATE.json --evidence-dir .lake/certification/t074-angular-projector
```

De bewijsacceptatie volgt [AXIOMS.md](../../AXIOMS.md). De certificering mag voor de formele resultaten uitsluitend geobserveerde PASS-statussen rapporteren. Rapporteer onuitgevoerde gates als `NOT_RUN`. De acceptatie betreft de L05-normalisatie. D7/D9 en fysische `α`-provenance behouden hun bestaande status.

## Trace

| Veld | Status |
|---|---|
| Story | `PLAN_ONLY` |
| Familie | `SST_T074`, met verwijzing naar T036 en T043–T045 |
| Lean-implementatie en certificering | `NOT_RUN` |
| Bewijstrace | Werk de frontmatter en overeenkomstige checkbox per voltooide stap bij. Archiveer de story met `✅` na geslaagde acceptatie. |
