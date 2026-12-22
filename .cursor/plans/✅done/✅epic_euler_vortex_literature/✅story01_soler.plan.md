---
name: S01 Planar patch regularity
overview: Formalize the dyadic Dini obstruction and state the exact scope of the planar Euler patch continuation theorem.
todos:
  - id: dyadic
    content: Prove the weighted tail identity and work out the inverse-square witness
    status: completed
  - id: contour
    content: Assess and formalize the conditional contour continuation interface
    status: completed
  - id: verify
    content: Verify the witness and document all analytic obligations
    status: completed
isProject: true
---

# Story 01 · Euler vortex patches beyond Dini regularity

[Epic](✅epic.plan.md) · [Juan Soler, arXiv:2612.27154v1](https://arxiv.org/abs/2612.27154v1)

PDF SHA-256 `0b2d77cbb30c8fafc33dbfd387b9e05778dedf9b95422630e82a861be8099dd5`.

## Analyse

Voor een positief georiënteerde reguliere Jordanrand van een vlakke patch met vorticiteit één gebruikt Soler de eenheidstangent in genormaliseerde booglengte. Voor `1 < p < ∞` levert het kritieke `B^(1/p)_(p,1)` lokale welgesteldheid van de contour, een begrensde ruimtelijke snelheidsgradiënt en continue afhankelijkheid in de kritieke topologie. Dezelfde paper bewijst, binnen die oplossingklasse, voortzettingscriteria via de kritieke norm of de tijdintegraal van de Lipschitzconstante. De levensduurondergrens hangt bij genormaliseerde booglengte alleen van die intrinsieke norm en p af. Zie stellingen 1.1 en 1.2, pp. 5–6, en propositie 4.2.

Propositie 1.4 en §3.5 bouwen kritieke tangenten met divergerende eenzijdige absolute Dini-integralen. Voor de geneste profielen met summabele amplitudes `a_j ≥ 0` is de divergentie gelijkwaardig aan `Σ j a_j = ∞`, ook kort na transport van het accumulatiepunt. §4.3 geeft een afzonderlijk C¹-voorbeeld met onbegrensde initiële snelheidsgradiënt ondanks alle zwakkere `q > 1`-normen. Stelling 1.3 geeft bovendien verlies van geometrische C¹-continue afhankelijkheid op afnemende tijden en op een gemeenschappelijk interval van positieve tijden. De tweede constructie heeft uniform begrensde kritieke beginnormen, met convergentie van de invoer in de zwakkere topologie. Deze uitspraken gaan over de interface. De unieke Yudovich-oplossing in de klasse met begrensde vorticiteit blijft het kader.

## Gevolg voor de families

- T065 gebruikt een begrensde gradiënt van de referentieoplossing voor zijn relatieve-energie-estimaat. Soler geeft een manier om een gradiëntcontrole af te leiden in zijn 2D-patchmodel. Zijn tegenvoorbeelden blokkeren de vervanging van die controle door alleen C¹-randregelmatigheid of zwakkere kritieke sommabiliteit. Het gemeten verschil betreft de geometrische C¹-topologie. De T065-bewijzen voor L²-energie en strandlinking hebben andere aannames en observabelen. [VortexStability](../../../../SST/FiniteCore/VortexStability.lean)
- T015/T036 en het T061/T062-contract werken met een ruimtelijk gladde, compacte Ruban-bron in 3D. Patchvorticiteit is een indicatorfunctie in 2D. Bij toepassing op T009 of T063 moet men de regulariteit van de materiële lus en de Euler-flow afzonderlijk verifiëren. [Kelvin](../../../../SST/Vorticity/Kelvin.lean) · [T062](../../../../Integration/T062_WHOLE_SPACE_BIOT_SAVART.md)

## Werk en acceptatie

- [x] Lean controleert de eindige identiteit `Σ(k=1..N) Σ(j=k..N) a_j = Σ(j=1..N) j a_j`, de oneindige identiteit voor niet-negatieve reeksen, het inverse-kwadraatvoorbeeld en summabiliteit bij eindige steun.
- [x] Lean controleert de voorwaardelijke restart-stap uit een expliciete lokale bestaansduur en een uniforme kritiek-normgrens. Een concrete contouradapter heeft nog hypotheses of bewijs voor periodiciteit, chord-arc-controle en het analytische restart-lemma nodig. Een tangentprofiel vraagt tweezijdige schattingen voor de echte eenzijdige Dini-integralen.
- [x] De gerichte Lean-check, de axiomaudit van de hoofdstellingen en online Windows-certificering G0–G6 zijn geslaagd. De kritieke Cauchy-operatorgrens, identificatie met de Yudovich-flow en dynamische discontinuïteitsconstructie blijven afzonderlijke bewijsverplichtingen.

## Hervatting

De eerdere poging liet de dyadische identiteiten, de eindigsteuncontrole en het inverse-kwadraatvoorbeeld achter in `Verification/SolerDyadic.lean`. De module gebruikt nu gerichte Mathlib-imports en bevat ook een voorwaardelijke restart-stap. Die stap gebruikt een antitone lokale levensduur, een positieve levensduur bij de uniforme normgrens en een expliciete hypothese dat een reguliere slice kan worden voortgezet. Periodiciteit, chord-arc-controle en de analytische constructie van die slices blijven open voor een concrete contouradapter.

De Windows-herhaling met Lean 4.34.0-rc2 en `LEAN_NUM_THREADS=2` slaagde voor `lake env lean -DwarningAsError=true Verification/SolerDyadic.lean`. De hoofdstellingen gebruiken alleen `propext`, `Classical.choice` en `Quot.sound`. De eindcertificering controleerde 120 modules, 1874 geregistreerde declaraties en 167 regressietests. G7–G9 staan op `NOT_RUN`.

Trace · Theoremlocators 1.1–1.3, propositie 1.4, §§3.5 en 4.2–4.4. [Lean-bron](../../../../Verification/SolerDyadic.lean) · [Validatie](../../../../VALIDATION.md) · [Certificaat](../../../../.lake/certification/stories01-02-windows-final/CERTIFICATE.json)
