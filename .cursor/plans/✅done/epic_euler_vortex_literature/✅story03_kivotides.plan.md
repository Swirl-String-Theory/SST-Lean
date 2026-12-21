---
name: S03 Filament currents and circulation
overview: Instantiate the preprint's weak-current and circulation bridge on the existing coherent Ruban strand representation.
todos:
  - id: weak-refinement
    content: Construct finite closed-filament approximations and prove weak current convergence
    status: completed
  - id: meridian
    content: Prove preservation of meridional circulation and exterior non-exactness
    status: completed
  - id: verify
    content: Verify the nonzero and zero circulation controls and run certification for production changes
    status: completed
isProject: true
---

# Story 03 · A Geometric Approach to Eulerian Vortex Dynamics

[Epic](../../epic_euler_vortex_literature/epic.plan.md) · [Demosthenes Kivotides, arXiv:2612.16623v1](https://arxiv.org/abs/2612.16623v1)

PDF SHA-256 `d42642725f2fbc9ee340ba4cd02b7da3d7e69b912418b1ed7e7af8d397b3e084`.

## Analyse

- §III leidt de Euler-impulsvergelijking en druk-Poissonvergelijking via de materiële beschrijving af. Hieruit volgt een bruikbare schakel naar de algebraïsche T050-bron. T064 vraagt daarnaast geslotenheid van de drukvorm voor een voorgeschreven rigide baan. De Poissonrelatie geeft alleen de divergentievoorwaarde voor de drukgradiënt.
- §IV geeft een geregulariseerde Biot–Savart-Hamiltoniaan met Rasetti–Regge-presymplectische vorm voor lijnvortices. Tangentiële variaties corresponderen met herparametrisering van de contour. §V bewijst Galileï-quasi-invariantie van de actie in de gebruikte periodieke sector met individuele nulwinding. De zwakkere voorwaarde `Σ Γᵢ wᵢ = 0` is de nulmoduscompatibiliteit voor periodieke vectorpotentiaalreconstructie. De vorticiteit laat bovendien de uniforme gemiddelde snelheid vrij. Zie vergelijkingen (180), (212)–(217). De tangentiële contourvrijheid en de passieve normaalframerotatie van T047 hebben verschillende acties op de data.
- §VI A gebruikt een coherente verzameling gesloten filamenten, vaste totale circulatie, voorgeschreven zwakke stroomconvergentie en een **vast** glad regularisatiekernel. De zwakke limiet is distributief divergentievrij en convolutie met dat vaste kernel commuteert met de limiet. §VI C leidt het meridionale periodegetal af via een gladde testvorm in de tube, fluxconstantie en Stokes. De testvorm is essentieel, want zwakke stroomconvergentie geeft op zichzelf geen trace op een vaste doorsnede. De niet-nul periode levert niet-exactheid van de gesloten exterieurvorm. De identificatie met gehele homologie en de Rham-cohomologie gebruikt de gebruikelijke pairing. Zie vergelijkingen (222)–(225), (238)–(240) en (259)–(263).

## Gevolg voor de families

- T015/T036 hebben al een coherente Ruban-strandrepresentatie en een concrete Biot–Savart-velocity. Gebruik `strandTube_current_identity` als limietidentificatie en de bestaande exacte doorsnedecirculatie als test. T026 levert exterieurperioden en de obstructie tegen een globale scalaire potentiaal. T029 heeft een afzonderlijke Madelung-winding. Een niet-nul reële Euler-periode geeft dezelfde soort topologische obstructie, terwijl de kwantisering van Γ een zelfstandig fysisch inputprobleem blijft. [Ruban-strandstroom](../../../../SST/FiniteCore/RubanStrandCurrent.lean) · [Register](../../../../THEOREM_REGISTRY.json)
- T013/T014/T063 kunnen de meridiaan- en herparametriseringsresultaten hergebruiken onder hun gladde hypotheses. Zwakke stroomconvergentie alleen controleert geen kwadratische heliciteit, Gauss-linking tussen samenvallende strengen of wervelkerndynamiek. De T023-energie met scherpe chord-cutoff, de T015/T062 ongeregulariseerde whole-space velocity en de vaste-kernelactie zijn drie verschillende analytische objecten. [T062](../../../../Integration/T062_WHOLE_SPACE_BIOT_SAVART.md) · [T063](../../../../Integration/T063_MATERIAL_TWIST_TRANSPORT.md)
- T050 en T064 hebben een aanknopingspunt voor een latere drukcompatibiliteitscheck. De drukafleiding geldt in klassieke Euler-dynamica. De preprint bespreekt een relativistische uitbreiding als toekomstig werk. [Drukbron](../../../../SST/FiniteCore/TwistClosure/EulerPressureChirality.lean) · [T064](../../../../Integration/T064_RELATIVE_EQUILIBRIUM.md)

## Werk en acceptatie

- [x] Construeer de eindige benadering met meetbare dichtstbijzijnde labels in de transversale schijf. Lean gebruikt de profielmassa van elke vezel maal Γ. `filament_closed` en `filamentWeights_sum` bewijzen geslotenheid en exacte getekende massasom bij elke resolutie. `finiteFilamentCurrent_tendsto` gebruikt continuïteit van de geïntegreerde raaklijntest, gedomineerde convergentie op compacte steun en `strandTube_current_identity`. De eindconclusie geldt voor elk continu ruimtelijk vectortestveld.
- [x] `finiteFilamentCurrent_gradient_eq_zero` bewijst het verdwijnen op gradiënttests door de hoofdstelling van de integraalrekening. `finiteFilamentCurrent_kernel_tendsto` specialiseert de limiet naar een willekeurige component van convolutie met een vast continu kernel, puntsgewijs. Voor de meridionale flux gebruikt Lean rechtstreeks de unieke doorsnijding per gesloten filament, de exacte gewichtsoptelling en de bestaande polar-Stokes-identiteit. De annulus tussen `aStar` en `r` draagt nul vorticiteit. `meridian_not_exact` sluit een scalaire potentiaal langs de buitenmeridiaan uit bij `Γ ≠ 0`. Bij Γ = 0 volgt periode nul. De Rham-dualiteit is een apart resultaat.
- [x] De gerichte Lean-build, `lake build SST` en de directe Lean-controles voor `Γ > 0`, `Γ < 0` en `Γ = 0` zijn geslaagd. Online Windows-certificering G0–G6 PASS, met 120 modules, 1874 gecontroleerde declaraties en 167 regressietests. G7–G9 `NOT_RUN`. De daadwerkelijke Euler-dynamica van de verfijningsreeks blijft een aparte onderzoeksvraag. [VALIDATION.md](../../../../VALIDATION.md)

## Vervolgfases

De gevraagde uitvoering omvat de filamentlimiet en meridionale circulatie. De twee overige onderzoeksvragen uit deze story blijven als vervolg bewaard.

- Tweede tranche voor T050. Leid in Euclidische coördinaten voor voldoende gladde, incompressibele, ongedwongen Euler met constante `ρ > 0` af dat `Δp = −ρ Σᵢⱼ (∂ᵢuⱼ)(∂ⱼuᵢ)`. Hergebruik `pressurePoissonSource` en houd dynamische en kinematische drukconventies expliciet. Bewijs als negatieve controle voor de omkering dat `u = (y,0,x²)`, `p = 0` solenoïdaal is en de Poissonrelatie vervult, terwijl `(u·∇)u = (0,0,2xy)` geen gradiëntveld is op heel `ℝ³`.
- Vervolgfase voor §IV–V. Bewijs eerst het verdwijnen van de scalaire driedubbele integraal wanneer één variatie tangentieel is. Voor de periodieke reconstructie is een tweefilamentencontrole met gelijke circulaties en windingsvectoren `w` en `−w` een concrete scheiding tussen nulmoduscompatibiliteit en de actiesector. De constructie van de Hamiltoniaanse variatie, de globale periodieke actie en elke gelijktijdige verwijdering van regularisatie blijven aparte verplichtingen.

Trace · §§VI A–C. [Lean-module](../../../../SST/FiniteCore/RubanFilamentRefinement.lean) · [Register T015](../../../../THEOREM_REGISTRY.json) · [Certificaat](../../../../.lake/certification/story03-kivotides-final/CERTIFICATE.json)
