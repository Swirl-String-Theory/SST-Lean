> **Schedule superseded (2026-12-16).** Active scheduling for this research contract lives under RC9: [`.cursor/plans/✅done/✅epic_rc9_electron_closure/✅epic.plan.md`](✅done/✅epic_rc9_electron_closure/✅epic.plan.md) (continuum **T054–T080**). This file remains the historical v0.2.1 source text; do not delete or shorten it. RC9 is `PLAN_ONLY` until explicit owner EXECUTE. No silent registry allocation.

**Onderzoeksroadmap · 11 december 2026 · versie 0.2.1 · EXPLORATORY / NOT CERTIFIED**

Doel: een elektronmodel binnen Swirl-String Theory (SST) afleiden zonder de te voorspellen elektronobservabelen via closure-inputs terug te voeren. Electron Closure omvat massa en inertie, elektrische lading en elektromagnetische koppeling, spin en statistiek, en magnetisch moment. Een numerieke overeenkomst met een eerder gekalibreerde grootheid is geen onafhankelijke voorspelling.

> [!CALLOUT] 🎯
>
> **Prioriteit D1 — translationele inertie.** Bepaal de energie–impuls-Hessiaan van één vaste finite-core Ruban Trefoil-toestand. Test eerst de dimensieloze inertierelatie; bepaal pas daarna de absolute normalisatie. Dit is de vervolgstap uit *Map Electron Closure Derivation* (28 november 2026).

> **Parallelle D0-tranche — Trefoil Closure.** Herstel de historische α-afwijking (\~0,08–0,09%, gebruikerscorrectie; exacte run nog te verifiëren), audit ideal.txt versus RouteB_BEM en bevries de α-blinde Ruban-route. Zie §9 voor routecontract, gates TC00–TC10 en SST-Lean-kandidaatstellingen. Geen wijziging in D1-prioriteit of certificeringsstatus.

# 1. Epistemische classificatie

| Klasse | Betekenis |
| - | - |
| VAST | Wiskundige identiteit, experimenteel vastgesteld referentiefeit, of bewezen resultaat binnen vermelde voorwaarden. |
| DEF | Definitie; geen fysische voorspelling. |
| POST | SST-modelpostulaat of gekozen externe input. |
| COND | Afleiding die geldig is onder expliciete, nog te toetsen aannames. |
| HYP | Onbewezen mechanisme of kandidaatrelatie. |
| CAL | Kalibratie met empirische doelwaarde; niet onafhankelijk. |
| OPEN | Afleiding ontbreekt of bewijs is onvoldoende. |

**VAST buiten SST:** klassieke Euler-vergelijkingen voor een ideale vloeistof, Kelvin-circulatiebehoud onder de vereiste voorwaarden, en de gemeten elektronobservabelen. De experimentele relativistische dispersierelatie vormt het vergelijkingsdoel, geen automatisch gevolg van Euler. **POST binnen SST:** de driedimensionale incompressibele, inviscide drager, de knoopinterpretatie van de elektroncarrier en de operationele causale snelheid. Geen van deze postulaten bewijst dat een Ruban Trefoil een elektron is.

```math
\nabla\cdot\mathbf u=0,\qquad \partial_t\mathbf u+(\mathbf u\cdot\nabla)\mathbf u=-\frac{\nabla p}{\rho_{\!f}},\qquad \boldsymbol\omega=\nabla\times\mathbf u
```

# 2. Closure-inputs en provenance

| Input | Status en huidige waarde | Onafhankelijke afleiding vereist |
| - | - | - |
| Karakteristieke swirl-snelheid | POST/CAL; 1.09384563 × 10⁶ m/s | Spectrale of constitutieve selectie; audit of α en c al als input zijn gebruikt. |
| Horn-schaal r_c | POST/CAL; 1.40897017 × 10⁻¹⁵ m | Radiusselectie uit energie, topologie en profiel; audit afhankelijkheid van m_e, α, ħ. |
| Effectieve dichtheid ρ_f | OPEN; legacy referentiewaarde 7.0 × 10⁻⁷ kg/m³ | Onafhankelijke absolute responsmeting of constitutieve wet; geen elektronmassa als fit. |
| ρ_core / horn-envelope | CAL; 3.8934358266918687 × 10¹⁸ kg/m³ | Afleiden uit drager en constitutieve respons; niet als lokale materiaal- of tubedichtheid behandelen. |
| F_swirl^max | CAL-kandidaat; 29.053507 N | Maximale kracht uit spanningsintegraal of respons; herkomst van de bestaande normalisatie auditen. |
| Γ₀ en ω_c | COND/DEF; 9.68361918 × 10⁻⁹ m²/s en 7.763440711 × 10²⁰ s⁻¹ | Γ₀ = 2πr_cv\* veronderstelt het bedoelde circulatiepad; ω_c = v\*/r_c is een hoekfrequentieschaal, niet noodzakelijk vorticiteit. |
| c en torsiesector | POST / OPEN | Onafhankelijke hyperbolische propagatiesector, invariantie en koppeling met core-inertie. |
| m_e | VAST als empirische referentie; CAL waar gebruikt in closure | Voorspelling uit onafhankelijk bepaalde E₀ en M_I. |
| ħ / actie-eenheid | VAST als SI-constante; OPEN als emergente SST-actie | Symplectische structuur, fysieke actievariabele en kwantisatiemechanisme afleiden. |
| e, α, EM-impedantie | VAST als referentie; OPEN als SST-koppeling | Conservatiestroom, Gauss-flux en absolute EM-normalisatie onafhankelijk bepalen. |
| Spin 1/2, fermionstatistiek | VAST als experimenteel doel; HYP als knoopeigenschap | Configuratieruimte, rotatieholonomie, exchange-sector en kwantisatie. |
| μ_e en g_e | VAST als referentie; OPEN als SST-voorspelling | Stroomverdeling, spin en magnetische respons uit voorgaande afleidingen. |

Notatie: v\* staat uitsluitend voor de canonieke karakteristieke swirl-snelheid. De horn-envelope-radius r_c is niet automatisch de lokale tube-radius a_core. Houd ρ_f, ρ_E, ρ_m en ρ_core strikt gescheiden. Voor zuivere swirl-kinetische energie geldt conditioneel:

```math
\rho_{\!E}=\tfrac12\rho_{\!f}\left|\mathbf u\right|^2,\qquad \rho_{\!m}=\frac{\rho_{\!E}}{c^2},\qquad \rho_{\text{core}}=\frac{m_ec^2}{2\pi v_*^2r_c^3}
```

De laatste vergelijking is de bestaande horn-envelope-closure; het is geen onafhankelijke schatting van lokale resolved-core-dichtheid. De canonieke swirl-kinetische referentiedichtheid bij v\* bedraagt ongeveer 4.18874 × 10⁵ J/m³ en de bijbehorende massa-equivalente dichtheid 4.6606 × 10⁻¹² kg/m³. Deze waarden zijn afgeleid uit de legacy-input ρ_f, niet gemeten.

# 3. Circulariteitsaudit

**C1 — massa en horn-envelope.** Substitutie van de horn-closure in E_horn = 2πρ_core v\*²r_c³ levert identiek E_horn = m_ec². Daarmee wordt de elektronmassa teruggegeven, niet voorspeld. De afgeleide massa mag geen PASS krijgen voor onafhankelijke absolute closure.

**C2 — actie, α en lengteschaal.** De canonieke getallen zijn numeriek consistent met v\* = αc/2 en r_c = αħ/(2m_ec) (halve klassieke elektronradius). Behandel dit als een aangetoonde numerieke overeenkomst en een te auditen mogelijke herkomst, niet als geverifieerde provenance van de nieuwste Canon. Indien beide relaties daadwerkelijk als inputs zijn gebruikt, volgt de volgende identiteit:

```math
J_{\rm proxy}=2\pi\rho_{\text{core}}v_*r_c^4=\frac{m_ec^2r_c}{v_*}=\hbar
```

Numeriek J_proxy ≈ 1.05457 × 10⁻³⁴ J·s. Dit is geen bewijs dat J_proxy de canonieke actie van een Euler-eigenmode is, noch dat die actie gekwantiseerd is. De factor 2π moet uit de fase-ruimteconventie volgen, niet worden gekozen om ħ terug te krijgen.

**C3 — maximale kracht.** De kandidaat πρ_core v\*²r_c² reduceert algebraïsch tot m_ec²/(2r_c) ≈ 29.0535 N. Deze numerieke match toont dat een dergelijke route de massa-closure erft; de exacte canonieke krachtprovenance moet worden bevestigd. Een echte krachtvoorspelling vereist een onafhankelijk afgeleide spanning en een gedefinieerd belastingsoppervlak.

**C4 — dichtheid en absolute schalen.** Voor homogene Euler-dynamica met vaste geometrie en snelheid laat ρ_f → λρ_f en p → λp de kinematica intact terwijl energie en Kelvin-impuls met λ schalen. Een genormaliseerde baan, frequentieratio of dimensieloze Hessiaan identificeert de absolute dichtheid dus niet. De eerdere ρ_f Scaling Audit blijft een noodzakelijke parallelle route.

**C5 — EM en g-factor.** Een lading uit een formule die e of α reeds normaliseert, een spin uit het opleggen van ħ/2, of een moment uit μ_B = eħ/(2m_e) is geen zelfstandige elektronclosure. Een g-ratio kan wel een aparte dimensieloze test zijn, mits μ en S onafhankelijk uit het model komen en g niet is gefit.

**C6 — relativistische inertie.** Een effectieve massa definiëren als E₀/c² en die vervolgens inzetten als inertiematrix bewijst niets. Evenmin mag de Lorentzfactor als correctie aan de energie worden toegevoegd om de gewenste Hessiaan af te dwingen. De Hessiaan moet uit de dynamische energie–impuls-branch volgen.

# 4. Afhankelijkheidsschema

```mermaid
flowchart TD
  D0[D0: provenance en fixed-state carrier] --> D1[D1: translationele inertie]
  D0 --> D2[D2: onafhankelijke dichtheid en schalen]
  D0 --> D3[D3: torsie en causale propagatie]
  D0 --> D4[D4: symplectische actie en modi]
  D1 --> D5[D5: absolute massa]
  D2 --> D5
  D3 --> D5
  D4 --> D6[D6: spin en statistiek]
  D3 --> D7[D7: EM veld en stroom]
  D2 --> D7
  D4 --> D7
  D5 --> D8[D8: magnetisch moment]
  D6 --> D8
  D7 --> D8
  D5 --> D9[D9: blinde electron closure]
  D6 --> D9
  D7 --> D9
  D8 --> D9
  D4 --> R[Relational clock en T/R-fasen: afzonderlijk vervolg]
  D3 --> R
```

Dit schema is een voorgestelde uitvoeringsvolgorde, geen bewijs dat de pijlen fysisch geldig zijn. D1 kan starten met een conditioneel vastgezette referentiesnelheid en geometrie; D2 en D3 zijn parallelle noodzakelijke routes voor absolute en Lorentz-compatibele closure. De A087-audit en de voorgestelde relationele klok (T/R-fasen) zijn afhankelijk van fysieke mode- en actieafleidingen; zij zijn geen vervanging voor D1–D8.

# 5. Wiskundige hoofdafleiding D1

## 5.1 Energie en impuls van de carrier

Neem een gelokaliseerde finite-core vorticiteitsverdeling in een onbegrensde vloeistof met passende afname op oneindig, of een expliciet gedocumenteerde begrensde variant met de correcte randtermen. De zuiver hydrodynamische referentie is:

```math
E_{\rm hyd}=\frac{\rho_{\!f}}{2}\int_{\mathbb R^3}|\mathbf u|^2\,d^3x,\qquad \mathbf I_K=\frac{\rho_{\!f}}{2}\int_{\mathbb R^3}\mathbf x\times\boldsymbol\omega\,d^3x
```

Een volledige SST-berekening vereist E = E_hyd + E_add en P = I_K + P_add, met E_add en P_add uit dezelfde expliciete actie of constitutieve wet; geen dubbel tellen. Kelvin-impuls is niet zonder verdere afleiding het volledige canonieke momentum. I_K heeft eenheid kg·m/s; E heeft eenheid J. Bij een bewegende referentietoestand moet de fysieke rustbranch worden geïdentificeerd, niet door louter een willekeurige impulsverschuiving.

## 5.2 Energie–impuls-branch en inertiematrix

Construeer bij vaste knoopklasse, circulatie en interne toestand een continue familie van stationaire of relatieve evenwichtstoestanden. Een constrained variatie van E − U·P levert, indien de variaties en momentumgenerator consistent zijn, de relatie ∂E\*/∂P = U. Voor een gladde rustbranch met P = 0 en U = 0:

```math
E_\star(\mathbf P)=E_0+\tfrac12\mathbf P^{\mathsf T}M_I^{-1}\mathbf P+O(|\mathbf P|^3),\qquad (M_I^{-1})_{ij}=\left.\frac{\partial^2E_\star}{\partial P_i\partial P_j}\right|_{\mathbf P=0}
```

Bij een niet-even branch moeten oneven termen worden gerapporteerd; de relativistische referentie is even. Definieer de closure-test zonder m_e te gebruiken:

```math
\mathcal K=\frac{E_0}{c^2}M_I^{-1},\qquad \mathcal K\stackrel{?}{=}\mathbf 1_3,\qquad \varepsilon_K=\|\mathcal K-\mathbf 1_3\|_2
```

De Hessiaan heeft eenheid kg⁻¹ en K is dimensieloos. Alle eigenwaarden moeten positief zijn; de off-diagonale termen en anisotropie moeten naar nul convergeren in de fysisch relevante, niet kunstmatig gemiddelde toestand. Een hoge anisotropie of een negatieve eigenwaarde kan de kandidaat falsificeren. Als de rustbranch niet bestaat, blijft de test BLOCKED.

## 5.3 Dimensieloze vooranalyse

Voor de Euler-only referentie met lengte L = r_c, snelheid V = v\* en dichtheid ρ_f gelden de natuurlijke eenheden:

```math
E_{\rm ref}=\rho_{\!f}L^3V^2,\qquad P_{\rm ref}=\rho_{\!f}L^3V,\qquad \mathcal K=\frac{V^2}{c^2}\widehat E_0\nabla_{\widehat{\mathbf P}}^2\widehat E_\star
```

Deze laatste formule geldt wanneer E en P met dezelfde opgegeven eenheden worden geschaald. Als alle termen onder een uniforme dichtheidsschaal proportioneel veranderen, valt de absolute dichtheid weg uit K. Voor de canonieke V is V²/c² ≈ 1.33128 × 10⁻⁵. Een Euler-only branch met dimensieloze energie–Hessiaanproduct van orde één zou dan niet aan de c-genormaliseerde closure voldoen. De vereiste productmatrix is circa 7.5116 × 10⁴ maal de identiteit. Dat is een concrete schaaldiagnose, geen reeds gemeten uitkomst. Een extra sector kan de scaling wijzigen; dan moet de schaalafleiding opnieuw worden uitgevoerd.

# 6. Validatiegates en stopcriteria

Alle drempels hieronder zijn voorgestelde pilotcriteria, vooraf te bevriezen; ze zijn geen empirische precisie-eisen of reeds behaalde resultaten. Voor absolute elektronobservabelen gelden uiteindelijk gepubliceerde experimentele onzekerheden en een onafhankelijk theoretisch onzekerheidsbudget. PASS alleen bij uitgevoerd bewijs binnen de afgebakende scope; FAIL bij een robuuste strijdigheid; BLOCKED bij ontbrekende prerequisite; UNRESOLVED bij onvoldoende numerieke of theoretische resolutie.

| Gate | Afleiding / meetbare toets | Huidige status |
| - | - | - |
| D0 | Provenance-DAG voor alle parameters; dimensional audit; vaste seed, profiel en invarianten; geen verborgen target-afhankelijkheden; rustbranch gevonden of expliciet geblokkeerd. | OPEN |
| D1 | 3D Hessiaan uit ±impulsen en gemengde richtingen; positieve eigenwaarden; pilot ε_K ≤ 0.01 inclusief foutbudget; resolutie- en stapconvergentie. | OPEN — eerst |
| D2 | Rangtest van absolute responsobservabelen t.o.v. vrije parameters; minstens één onafhankelijke dimensievolle schaalrespons; geen m_e/e/ħ-fit; onzekerheidspropagatie. | OPEN |
| D3 | Afgeleide causale mode, goedgesteld propagatieprobleem, dispersion relation; c-compatibiliteit zonder opgelegde correctiefactor; check anisotropie en lage-frequentielimiet. | OPEN |
| D4 | Afgeleide symplectische 2-vorm, niet-ontaarde modale paren, J=(1/2π)∮p dq; adiabatisch behoud binnen foutbudget; kwantisatieregel afzonderlijk afleiden. | OPEN / BLOCKED voor volledige actieclosure |
| D5 | Onafhankelijke E₀ en M_I; E₀/c² en alle inertie-eigenwaarden consistent met m_e binnen vooraf bepaald gecombineerd foutbudget. | BLOCKED: D1–D3 |
| D6 | 2π/4π rotatieholonomie, exchange van twee identieke carriers, spinoperator/algebra en S²-spectrum; fermionsector uit configuratieruimte/kwantisatie, niet opgelegd. | BLOCKED: D4 |
| D7 | Afgeleide conserved current, ∂tρ_q+∇·j=0; Gauss-flux en teken/eenheid van Q; absolute koppeling en Maxwell-limiet inclusief veldpropagatie. | BLOCKED: D2–D4 |
| D8 | Magnetisch moment uit fysische stroomintegraal; respons aan zwak extern testveld en g-ratio; teken, g≈2 plus anomalie afzonderlijk toetsen. | BLOCKED: D5–D7 |
| D9 | Blind/revealed-protocol; alle vier observabelengroepen met één bevroren parameterset, onzekerheden en onafhankelijke targets; geen retrospectieve tuning. | BLOCKED |

Voor D6 geldt: een rotatiegevoelige knoop, heliciteit of writhe op zichzelf impliceert geen spin-1/2 of fermionstatistiek. Voor D7 moet de elektrische stroomdichtheid j in A/m² uit de fysica volgen. Voor D8 is de gebruikelijke stationaire, gelokaliseerde stroomreferentie:

```math
Q=\int\rho_q\,d^3x,\qquad \boldsymbol\mu=\tfrac12\int\mathbf x\times\mathbf j\,d^3x,\qquad \boldsymbol\mu_e=-g_e\frac{e}{2m_e}\mathbf S
```

De laatste formule is het experimentele vergelijkingsmodel voor een elektron (e > 0), niet een SST-afleiding. Voor spin-1/2 geldt S² = 3ħ²/4, terwijl een spinprojectie ±ħ/2 is. Deze doelen blijven afzonderlijk.

# 7. Eerstvolgende concrete afleidingsstap

**D1a — Fixed-state translational inertia pilot.** Gebruik SST Framework v1.1.2, Euler Trajectory Generator v0.4.0 en de bevroren Ruban Trefoil-seed als referentiebaseline. Begin met Euler-only; voeg extra termen pas toe wanneer hun actie, momentum, normalisatie en provenance expliciet zijn. Niet automatisch een nieuwe family-ID toewijzen voordat het catalog_index is gecontroleerd.

- [ ] Leg tube-radius, horn-schaal, circulatie, core-profiel, topologische invariant, domein en randvoorwaarden vast. Verifieer of de rustbranch bestaat en of het seed een evenwicht of alleen een geometrische initiële toestand is.

- [ ] Schrijf E_hyd en I_K in dimensieloze vorm en verifieer algebra, variatie en randtermen. Maak expliciet welke invarianten bij elke continuation worden vastgehouden.

- [ ] Construeer constrained branch bij 0, ±h e_i en ±h e_i ±h e_j. Gebruik drie geneste h-waarden, bijvoorbeeld 0.01, 0.005, 0.0025 in dimensieloze impuls, mits de branch lokaal geldig is. Bij symmetrische stencil: diagonaal [E(+h)−2E(0)+E(−h)]/h²; gemengde term uit vier hoeken met noemer 4h².

- [ ] Herhaal met N = 128, 256, 512 als initiële ladder; verfijn domein en core-discretisatie afzonderlijk. Rapporteer continuation-residu, E₀, P₀, convergentie, Hessiaan, eigenwaarden, ε_K, foutbudget en oneven termen.

- [ ] Gebruik pilot-residudrempel ≤ 10⁻⁶ in expliciet genormaliseerde norm, en relatieve verandering van K ≤ 0.5% tussen laatste twee verfijningen (of absolute norm indien K nabij nul); eis foutbudget ≤ 0.5 procentpunt op ε_K. Geen PASS bij ruisgedomineerde tweede afgeleide.

- [ ] Voer twee strikt gescheiden lanes uit: Python/C++ referentie en Intel Arc of NVIDIA CUDA GPU (dd32 waar ondersteund). Vergelijk genormaliseerde energie, momentum en K, met vooraf gefixeerde tolerantie van 0.5% voor K of een gedocumenteerde absolute variant. Niet-uitgevoerde lane is BLOCKED, nooit PASS.

- [ ] Voer dichtheidsrescaling λ = 0.1, 1, 10 uit. Controleer E en P ∝ λ, M_I ∝ λ en K invariant in de Euler-only baseline. Afwijking moet worden verklaard of gefalsificeerd; geen herfit.

- [ ] Stop bij ontbrekende rustbranch, veranderde topologie, ongedefinieerd momentum, instabiele stencil of niet-convergerende resultaten. Een overtuigende K ≠ I is een FAIL voor de geteste Euler-only kandidaat, niet automatisch voor iedere uitbreiding van SST.

**Minimale deliverables:** manifest met framework/seedversies en SHA-256, inputs en herkomst, vooraf vastgelegde drempels, referentie- en GPU-runstatus afzonderlijk, continuation-data, Hessiaanmatrix, convergentietabellen, scaling-audit en beslislogboek. Geen fysische PASS claim op basis van smoke-tests of een geometriehash.

**Beslissing na D1a:** bij convergente positieve maar c-incompatibele K, lokaliseer welke dynamische term ontbreekt; open D3 pas met een concrete constitutieve hypothese. Bij K ≈ I, start D2 voor absolute normalisatie en controleer dat geen verborgen target-invoer de uitkomst bepaalt. Bij onbesliste resultaten, verfijn uitsluitend de dominante foutbron.

# 8. Bronnen en grenzen

Interne basis: *Map Electron Closure Derivation*, 28 november 2026, inclusief verwijzing naar Canon v0.8.36 §§3, 6.4, 11.4, 11.16, S.11, S.43 en S.50; A087 hydrodynamica/action-proxy-audit; ρ_f Scaling Audit Phase 2. Het teruggevonden eerdere gesprek bepaalt de prioriteit. De volledige v0.8.36-tekst en A087-runartefacten zijn hier niet opnieuw geverifieerd; de oudere Canon v0.8.28 §3.10–3.11, v0.8.25 en Genesis Impedance Path Draft ondersteunen de dichtheidshiërarchie en horn-closure. Sectienummers en exacte recente provenance vóór een productierun opnieuw controleren. De roadmap rapporteert geen nieuwe simulatie- of certificeringsresultaten.

Externe vergelijkingsbronnen (LaTeX-bibliografie, geen bewijs van SST):

```latex
\bibitem{Saffman1992} P. G. Saffman (1992), \emph{Vortex Dynamics}, Cambridge University Press. doi:10.1017/CBO9780511624063.
\bibitem{ArnoldKhesin1998} V. I. Arnold and B. A. Khesin (1998), \emph{Topological Methods in Hydrodynamics}, Springer. doi:10.1007/978-1-4612-2086-8.
\bibitem{Goldstein2002} H. Goldstein, C. Poole and J. Safko (2002), \emph{Classical Mechanics}, 3rd ed., Addison-Wesley.
\bibitem{Jackson1999} J. D. Jackson (1999), \emph{Classical Electrodynamics}, 3rd ed., Wiley.
\bibitem{NISTCODATA} NIST, \emph{2022 CODATA Recommended Values of the Fundamental Physical Constants}, https://physics.nist.gov/cuu/Constants/.
```

**Eerstvolgende afleiding, in één zin:** leid de constrained Euler energie–impuls-branch van de finite-core Ruban Trefoil af en bepaal de volledige inertie-Hessiaan zonder m_e, ρ_core of een opgelegde Lorentzfactor als inertie-normalisatie te gebruiken.

# 9. Trefoil Closure — legacy, RouteB_BEM en Ruban (11 december 2026)

**Besluit TC-2026-12-11 — EXPLORATORY / NOT CERTIFIED.** Ruban is de voorkeurscarrier voor een nieuwe dynamische en spectrale toets, niet een gecertificeerde vervanger van ideal.txt. Houd de historische legacy-reconstructie, de statische BEM-reconstructie en de nieuwe Ruban-route gescheiden. Geen α-claim krijgt een fysische PASS op grond van een kleine afwijking alleen. D1a blijft de eerste fysische massa/inertie-afleiding; onderstaande TC-tranche concretiseert D0, D2, D4, D7 en D9 zonder hun prerequisites te omzeilen.

## 9.1 Drie routes en onafhankelijke outputs

| Route | Geometrie en afhankelijkheden | Vrije keuzes en risico's | Toetsbare output vóór EM-identificatie |
| - | - | - | - |
| L — legacy ideal.txt | Statische ideale 3₁-centerline (Gilbert 3:1:1, Fourier); v9.3 leest ideal.txt of fallback 30 modes; lengte 16.371637 bij referentiediameter 1; regulariseerde Biot–Savart-energie, radius/root/contact-model. | r_c, v\*, Γ₀, ρ_f; profiel, cutoff, plateau, N_geom/N_int, λ, exponent p, contactmodel, rootselectie. A_req = 1/(4π); selectie nabij a_nc en barrier_flat_at_rc kunnen de gewenste closure bevoordelen. | A_K, a_nc/r_c, alle stationaire wortels, energieverschillen, ropelength, convergentie; uitsluitend conditioneel op gekozen schalen. |
| B — RouteB_BEM | Statische gesloten tube rond knot + matched unknot; grensoperatoren Λ_R, Λ_T; gegeneraliseerd spectrum; pair-subtraction; soft-mode-/entropiebudget en spectrale normalisatie. | Tube-radius, horn/tube-ratio, mesh, geometrie, operator/BC, nullspace, cutoff M_max, match van referentie, N_soft, V_soft, b, eventuele fit van divergentie/finite part. | Eigenwaardeverhoudingen, positieve spectrumsector, degeneratie, ΔS_M, ΔF_pair en cutoff-/mesh-scaling. α-identificatie blijft HYP. |
| R — Ruban + onafhankelijke BEM | Bevroren Ruban T(2,3) seed; geparametriseerde finite-core tube, Euler-dynamica/relatief evenwicht en daarna dezelfde onafhankelijk gedefinieerde BEM-operatoren op dynamisch geselecteerde carrier en referentie. | Ruban vormparameter B₀, framing/twist, core-profiel, circulatie, lengte/impulsconstraints, branchselectie, domein, horn/tube-ratio en alle BEM-keuzes. Geen keuze op α. | Geometrische invarianten, stationariteits-/RPO-residu, dynamische stabiliteitsdiagnostiek, spectrum en pair-budget; pas na D7 een fysische α-kandidaat. |

**Geometriecontract.** Noteer centerline X(s), fysieke booglengte ℓ, tube-radius a_tube, horn-radius r_c, diameter 2a_tube, kromming, full reach (lokale kromming én doubly critical self-distance), oriëntatie, winding/framing en normalisatie. Gebruik ℒ_d = ℓ/(2a_tube), ℒ_r = ℓ/a_tube = 2ℒ_d. Controleer in ieder historisch budget welke conventie werkelijk gebruikt wordt; een factor twee is geen fitparameter. Indien χ_h = r_c/a_tube, dan ℓ = 2r_cℒ_d/χ_h. Een stationaire scalar radius is niet automatisch r_c en een ideal-knot minimum van ropelength is niet automatisch een stationaire Euler-toestand. Geen MinRad-only thickness-certificering.

## 9.2 Legacy — wat is algebra en wat is numeriek?

De in de library teruggevonden sst_ideal_trefoil_robustness_sweep_v9_3(1).py bevat expliciet r_c = 1.40897017e-15 m, v\* = 1.09384563e6 m/s, Γ₀,input = 9.68361918e-9 m²/s, ρ_f = 7e-7 kg/m³, A_req = 1/(4π), fallback-coëfficiënten en de root-/contactopties. De code documenteert a_nc = r_c sqrt(4π A_K). De eerdere audit van 11 december rapporteert bovendien selectie op nabijheid van A_req; dit moet met exacte uitvoerbranch en bronregels worden vastgelegd. De string PREFERRED_FIT_METHOD="plateau_0.8" komt niet overeen met de in de code opgesomde plateau_0.08; 0.8 is hier geen bewijs voor een afwijking in α. Bevries zowel ongewijzigde historische replay als een afzonderlijke gecorrigeerde replay.

```math
a_*=\frac{|\Gamma_0|}{2\pi v_*},\quad
\chi_{\rm eff}=\frac{a_*v_*}{|\Gamma_0|}=\frac1{2\pi},\quad
\frac{a_{\rm nc}}{r_c}=\sqrt{4\pi A_K}.
```

**COND/VAST algebra:** als Γ₀ = 2πr_cv\* als input is opgelegd, volgt a\_\* = r_c voor positieve schalen; als A_K = A_req, volgt a_nc/r_c = 1. Dit bewijst geen dynamische selectie. Option-B-contacttermen veranderen het stationariteitsprobleem; de contactvrije wortel mag niet worden gebruikt als bewijs van een algemeen contactmodel. Voor v\* = αc/2 leidt 2v\*/c per definitie tot α. Met de afgeronde canonieke snelheid levert dit 0.007297352557148, vrijwel exact de referentiewaarde: een leakage-diagnose, geen voorspelling.

De historische geometrische budgetvariant (zoals gerapporteerd in de audit van 11 december) is:

```math
y_L:=\alpha_L^{-1}=\frac{8\pi}{3}\mathcal L_K+
\frac{\Delta F_{\rm pair}}{2M_{\max}\mathcal L_K^2}.
```

Deze budgetvorm is een kandidaatmodel, geen bewezen elektromagnetische wet; onderscheid haar van de radiusclosure hierboven. De eerdere directe Ruban-substitutie rapporteert ℓ/R = 12.9010271026 en ℒ_K ≥ 41.88645163, waardoor de eerste term ≥ 350.907116616 wordt in de toen gebruikte conventie. Dit is een conditionele bound op de eerste term; een bound op het totaal vereist een afzonderlijke ondergrens voor de pair-correctie. De eerdere finite-shell-schatting ≥ 350.861282 is historisch gerapporteerd, niet opnieuw gecertificeerd. Verifieer exacte seed, radiusconventie, reach, pair-bound en afronding voordat dit als geometrisch no-go wordt gepromoveerd. Een correctie van orde −214 zou nodig zijn om y ≈ 137 te bereiken indien de eerste term ≈ 351 is; een dergelijke correctie mag niet achteraf worden ingevoerd. Voor die specifieke historische Ruban-substitutie is de oude normalisatie dus geen vanzelfsprekende route naar closure. Andere Ruban-states (zoals R0154) mogen niet met deze bound worden vereenzelvigd zonder hun eigen reach-audit.

## 9.3 RouteB_BEM — spectrale kandidaat

De teruggevonden eerdere archiefanalyse van RouteB_BEM(1).zip (11 december, geen nieuwe uitvoer in deze update) rapporteert 27 interne ZIPs met CRC-check, en de volgende historische waarden. Behandel deze als NUM: gerapporteerde numerieke aanwijzingen, niet onafhankelijk opnieuw uitgevoerde resultaten.

| Versie | y = 1/α | Relatieve fout y | Relatieve fout α |
| - | -: | -: | -: |
| BEMv13 | 137.147405009 | +0.081297% | −0.081231% |
| BEMv15 | 137.223563372 | +0.136872% | −0.136685% |
| BEMv17 / Stage-D | 137.154866766 | +0.086742% | −0.086667% |

Rekenreferentie: α_ref = 0.0072973525643 en y_ref = 137.03599917759; voor v17 was historisch de spread 5.89e-6 op y gerapporteerd over 16/16 grids. Die spread is geen onzekerheidsbudget voor operator-, geometrie- of normalisatiekeuze. BEMv18 onderzoekt b = 2; dit is een hypothese/diagnostiek, geen bewijs.

```math
\Lambda_Ru_j=\lambda_j\Lambda_Tu_j,\qquad
S_M=-\sum_{j=1}^{M}\log\lambda_j,\qquad
\Delta S_M=S_M(K)-S_M(0_1).
```

Vereis expliciete domeinen, binnen-/buitengebied, randvoorwaarden (BC), normale oriëntatie, functie- en inner-productruimte, gauge/nullspacebehandeling, self-adjointness en positiviteit op de gebruikte sector, gemeenschappelijke dimensies van Λ_R en Λ_T zodat λ_j dimensieloos is. Nul/negatieve eigenwaarden niet stilzwijgend wegfilteren. Match het unknot-probleem op vooraf gespecificeerde invarianten en dezelfde discretisatie/cutoffregel; identieke pair geeft exact ΔS_M = 0 als unit test. Definieer de brug ΔS_M → ΔF_pair inclusief aftrek, finite part en eventuele energie-eenheid; het logbudget zelf is dimensieloos.

```math
\mathcal N_{\rm RT}=M_{\max}\mathcal L_K^b,\qquad
y_B=\tfrac12\left[N_{\rm soft}V_{\rm soft}\mathcal L_K+
\frac{\Delta F_{\rm pair}}{M_{\max}\mathcal L_K^2}\right]\quad(b=2).
```

De vorm is overgenomen uit de eerdere RouteB-audit; betekenis en normalisatie van N_soft, V_soft en ΔF_pair moeten uit de exacte versiebron worden hersteld voordat de formule uitvoerbaar wordt. Alle termen in y_B moeten dimensieloos zijn. Verifieer G17-1 elliptische operatoren; G17-2 pair-subtraction/cancellatie; G17-3 eerste niet-nul symbolterm q\_{-2}; G17-4 spectrale schaalkoppeling en G17-5 multiknot-b=2-crosscheck. Bevries b op een onafhankelijke operator-/scalingafleiding, niet door één y te fitten. Een match met 137 kan geen keuzecriterium voor M_max, soft modes, operatoren of b zijn. D7 vereist vervolgens afzonderlijk bewijs dat y_B de laagenergetische elektromagnetische inverse koppeling representeert, niet slechts een dimensieloos getal.

## 9.4 Afhankelijkheid en α-leakage

```mermaid
flowchart TD
  A[Gemeten alpha en afgeleiden] --> C[Canonieke v, rc, Gamma en andere afgeleiden]
  C --> L[Legacy replay: conditioneel]
  I[Onafhankelijke dimensieloze geometrie en wetten] --> R[Ruban state selection]
  R --> G[Bevroren carrier en matched unknot]
  G --> B[Boundary element spectrum en pair budget]
  O[Onafhankelijke operatoren en schaalafleiding] --> B
  B --> Y[Bevroren y kandidaat]
  E[D7: onafhankelijke EM identificatie] --> Y
  Y --> V[Reveal en vergelijking]
  A --> V
```

**Verboden transitieve target-invoer voor de α-blinde run:** α, 1/α, e, r_e = αħ/(m_ec), a₀ = ħ/(m_ecα), Rydberg-/spectroscopische normalisaties die α coderen, gemeten EM-impedantie of ε₀/μ₀ voor reconstructie van α in het huidige SI, v\* ≈ αc/2, r_c ≈ r_e/2, daarvan afgeleide Γ₀, ρ_core en F_swirl^max, of datasetselectie op nabijheid van 137. Een canonical constant mag alleen terugkeren via aantoonbaar onafhankelijke provenance. c en ħ als expliciet externe SI-standaarden zijn niet op zichzelf α-lekkage; gebruik van e én een empirische EM-normalisatie is dat wel. Voor volledige Electron Closure geldt daarnaast de strengere D0-regel voor m_e en andere eigen targets. Laat A_req alleen in historische replay of als onafhankelijk bewezen geometrische identiteit toe. Schrijf dependency-DAG met bron/waarde/unit/hash/parents en label CAL, DEF, POST, COND, NUM, HYP of VAST. Een acyclische DAG alleen is onvoldoende: geen pad van target of proxy naar output, parameterkeuze, seedselectie of acceptatie van individuele runs.

## 9.5 Herstel van de vermoedelijke historische 0,08–0,09%-claim en blinde toets

Maak twee immutable manifests: H (historisch, α-afhankelijke inputs toegestaan, nooit onafhankelijke closure) en P (prediction, α-transitief vrij). Voor H: lokaliseer exact de oude outputregel, commit, script, ideal.txt/fallback-hash, inputwaarden, units, plateau/root/contactconfiguratie, backend en welke grootheid circa 0,08–0,09% afweek. Correctie 11 december 2026: de gebruiker vermoedt dat de oorspronkelijke herinnering 0,08…% betrof, niet 0,8%; BEMv13 (+0,081297% op y) en BEMv17 (+0,086742% op y) zijn beide plausibele kandidaten. Geen afzonderlijke 0,8%-run veronderstellen. Herhaal de geïdentificeerde run exact, inclusief eventuele fout; daarna alleen één wijziging per gecorrigeerde replay. Tot exacte bronidentificatie blijft TC00 UNRESOLVED.

Voor P: ontwikkel uitsluitend op dimensieloze geometrie/vergelijkingen en onafhankelijke kalibratiedata; bevries admissibele parameterintervallen, volledige selectieregel (ook tie-break), matched controls, mesh/cutoffladder, onzekerheidsbudget en code/hash vóór reveal. Laat onafhankelijke reviewer de targetvrije solver en manifest auditen; geen targetreferentie in runtime, fixtures, logs, modellen of ranking. De vergelijking draait in afzonderlijke reveal-fase. Omdat α algemeen bekend is, is dit een gecontroleerd holdout/provenance-protocol, geen claim van menselijke onbekendheid met de waarde.

```math
\delta_\alpha=\frac{\alpha_{\rm pred}-\alpha_{\rm ref}}{\alpha_{\rm ref}}
=\frac{y_{\rm ref}}{y_{\rm pred}}-1,\qquad
\delta_y=\frac{y_{\rm pred}-y_{\rm ref}}{y_{\rm ref}}.
```

Referentiewaarde uitsluitend voor reveal: voorgestelde nieuwe ronde pilotgrens |δ_α| ≤ 0.001 (0,10%) correspondeert met α ∈ [0.0072900552117357, 0.0073046499168643] en y ∈ [136.89910007751, 137.17317234994]. Dit is een vooraf te bevriezen onderzoeksbenchmark op het niveau van de vermoedelijke historische 0,08–0,09%-afwijking, geen exacte historische waarde of fysische experimentele acceptatiegrens. De strengere grens van exact 0,08% wordt door noch BEMv13 noch BEMv17 gehaald op basis van de gerapporteerde puntwaarden. Rapporteer signed α- en inverse-fout afzonderlijk; bij y>0 geldt δ_α = −δ_y/(1+δ_y). Voorgestelde pilot: totale conservatieve model-/numerieke foutbreedte op δ_α ≤ 0.0001 (0,01 procentpunt); numerieke component ≤ 0.00005 (0,005 procentpunt). Indien interval volledig binnen ±0.001: benchmark PASS uitsluitend na de overige pilotgates; volledig erbuiten: FAIL voor de bevroren kandidaat; overlap: UNRESOLVED. Geen tolerantie voor bewezen target-leakage. Empirische certificering vereist een gespecificeerde laagenergetische α, onafhankelijk gemeten referentie met onzekerheid en een fysisch afgeleide foutbegroting, veel strenger dan deze historische benchmark.

## 9.6 Falsificatiegates TC00–TC10 (voorgesteld, niet uitgevoerd)

| Gate / master | Passcriterium / falsifier | Startstatus |
| - | - | - |
| TC00 / D0 | Exacte historische circa 0,08–0,09%-output en manifest hersteld; H-replay reproduceert originele metric binnen gedocumenteerde tolerantie; anders historische claim onbeslist. | UNRESOLVED |
| TC01 / D0 | Volledige transitive provenance; nul targetpaden voor P; leakage ⇒ FAIL onafhankelijkheidsclaim, onbekende bron ⇒ BLOCKED. | BLOCKED |
| TC02 / D0 | Zelfde 3₁-topologie, chiraliteit en framing; full reach > a_tube; heldere diameter/radiusconventie, geen zelfcontact; N=128/256/512 initieel, verfijn tot stabiel. Topologie- of tube-injectiviteitsverlies ⇒ FAIL voor state. | OPEN |
| TC03 / D0,D4 | Onafhankelijke variatie/continuation, alle wortels en state-rangschikking; relatieve stationariteitsnorm ≤ 1e-6 als pilot; aparte RPO-residu en invarianten; geen gedwongen evenwicht. Geen geschikte branch ⇒ BLOCKED; robuuste strijdigheid met gepostuleerde selectie ⇒ FAIL. | OPEN |
| TC04 / D4 | Goedgesteld spectraal probleem, positieve dimensieloze eigenwaarden na vooraf gedefinieerde gauge-projectie; gevalideerde eenvoudige tube/unknot benchmark en identieke-pair nultest; niet-positieve fysische sector ⇒ FAIL. | BLOCKED |
| TC05 / D4 | Onafhankelijke mesh-, core-, domein- en M-ladders (min. drie elk); stabiele mode-matching; gecontroleerde finite part en foutbudget, geen extrapolatie over niet-convergente reeks. | BLOCKED |
| TC06 / D2,D4 | b=2 en soft-budget uit onafhankelijke analyse; multiknot- en schaaltest met 0₁, 3₁, 4₁, 5₂ en chirale/spiegelcontrols; voorspelde scaling faalt buiten foutbudget ⇒ FAIL; b onidentificeerbaar ⇒ UNRESOLVED. | BLOCKED |
| TC07 / D2,D7 | Identificeerbaarheid: Jacobiaan/SVD van onafhankelijke observabelen t.o.v. echte vrije parameters; nulrichting die y verandert ⇒ BLOCKED. Parameterintervallen vooraf; geen α-fit. | BLOCKED |
| TC08 / D0,D4 | Python/C++ referentie én Intel Arc DD32 of NVIDIA CUDA onafhankelijk uitgevoerd; vergelijk E, invarianten, eigenwaarden, ΔF_pair, y; pilot abs verschil δ_α ≤ 0.00005 en binnen gezamenlijk numeriek foutbudget, zonder target te gebruiken voor ranking (vergelijk y relatief vóór reveal). Onuitgevoerde lane BLOCKED. | BLOCKED |
| TC09 / D7,D9 | Afgeleide EM-koppeling uit conservatiestroom en Gauss-flux met juiste eenheden, Maxwell-limiet en onafhankelijke normalisatie; reveal eenmaal na hash-freeze; toets interval uit §9.5. Numerieke match zonder EM-brug blijft NUM. | BLOCKED |
| TC10 / D9 | Onafhankelijke reproductie door tweede implementatie/reviewer, één bevroren parameterset, alle D5–D8-observabelen plus onzekerheden; geen retrospectieve tuning. | BLOCKED |

De labels OPEN in deze tabel betekenen nog niet uitgevoerde onderzoekstaken, geen PASS. Gebruik operationeel PASS/FAIL/BLOCKED/UNRESOLVED in het Evidence Registry; voor alle niet-uitgevoerde lanes BLOCKED. Een FAIL geldt voor de gespecificeerde route/state en aannames, niet automatisch alle SST-uitbreidingen. Falsificatie van de simpele legacy-substitutie en een eventueel succes van de BEM-kandidaat zijn logisch onafhankelijke gebeurtenissen.

## 9.7 SST-Lean — kandidaatstellingen, geen geïmplementeerde bewijzen

Repo: [SST-Lean](https://github.com/Swirl-String-Theory/SST-Lean). Onderbrengen in v0.1.0 Formal Foundations & Electron Closure Audit. Begin met exact algebra en provenance; geen axioma dat de gewenste fysische uitkomst bevat. Voorgestelde symbolische stellingen (namen zijn ontwerp, geen bestaande declarations):

| ID / voorgestelde naam | Formele uitspraak en expliciete hypotheses | Status |
| - | - | - |
| L01 circulation_radius_identity | v>0, r>0, Γ=2πrv ⇒ Γ/(2πv)=r. | Elementaire algebra; Lean OPEN |
| L02 closure_target_identity | A=1/(4π), r>0 ⇒ r sqrt(4πA)=r; geen dynamisch bewijs. | Elementaire algebra; Lean OPEN |
| L03 alpha_proxy_circular | c>0, v=αc/2 ⇒ 2v/c=α. | Elementaire algebra; Lean OPEN |
| L04 horn_action_identity | positieve schalen + horn-density-closure + v=αc/2 + r=αħ/(2m_ec) ⇒ J_proxy=ħ; alpha≠0. | Conditionele algebra; Lean OPEN |
| L05 ropelength_scale_and_bound | uniform s>0, lengte en reach beide ×s ⇒ ℒ invariant; a≤reach ⇒ ℓ/a≥ℓ/reach. y_L≥(8π/3)ℒ alleen bij niet-negatieve pairterm; anders expliciete ondergrens meenemen. | COND; geometrische lemma's OPEN |
| L06 generalized_spectrum_positive | reële eindige matrices R,T symmetrisch positief-definiet, Ru=λTu, u≠0 ⇒ λ>0 via Rayleigh-quotiënt; continue elliptische operatorversie afzonderlijk. | Standaard eindig-dimensionaal lemma; Lean OPEN |
| L07 pair_subtraction_self_zero | gelijke eindige spectra, positieve eigenwaarden en cutoff M ⇒ ΔS_M=0. | Algebra; Lean OPEN |
| L08 target_free_eval | eindige DAG, geen target/proxy in transitieve voorouders van output/selector, deterministische node-evaluatie ⇒ wijziging van uitsluitend target-nodewaarden verandert output niet. | COND voor formeel model; volledigheid provenance externe audit |
| L09 inverse_error_relation | α_ref>0, y_pred>0 ⇒ δ_α=−δ_y/(1+δ_y); equivalentie van vooraf gedefinieerde intervallen. | Algebra; Lean OPEN |
| L10 normalization_b2 | uit expliciete symbool-/schaalhypotheses leiden exponent b=2 en cutoff-onafhankelijke finite part af; niet b=2 postuleren en als afleiding presenteren. | HYP/OPEN; analyse prerequisite |
| L11 electromagnetic_bridge | uit expliciete actie, conserved current, veldnormalisatie en Maxwell-limiet volgt y_B=4πε₀ħc/Q² (laagenergetisch, SI); Q en EM-normalisatie onafhankelijk. | HYP/OPEN; geen fysische axiomatisering als bewijs |

Lean 4/mathlib: leg types, units (dimension types of expliciete schaalfactoren), positivity, finiteness en denominator nonzero vast; geen sorry/admit/ongecontroleerde axiomata in vrijgegeven theorems; lake build, print axioms per theorem, exacte commit/toolchain en dependency lock. Een formeel lemma bewijst enkel zijn formele implicatie; numerieke spectra/reach en fysische postulaten vereisen apart bewijs of gecertificeerde numerieke intervallen. Gebruik rational intervalcertificaten voor eindige matrixclaims, niet onbegrensde float-toleranties als exact bewijs. Geen push of code-implementatie in deze roadmapupdate.

## 9.8 Uitvoeringsvolgorde en minimale deliverables

**Nu: D0/TC00–TC02.** Work: reconstructeer de vermoedelijke oude 0,08–0,09%-run inclusief exacte metric en sign; audit de legacy code, sst_trefoil_optionB_sweep.py, sst_calculation.py, sst_trefoil_stability.py en RouteB_BEM(1).zip versie voor versie; publiceer bronregels, hashes en provenance-DAG. Bevries twee geometrische tracks: ideal.txt historische replay en de Ruban T(2,3) referentie met SST Framework v1.1.2-RC2 / Euler Trajectory Generator v0.4.0; verifieer versies en seedhash vóór uitvoer. Gebruik dezelfde BEM-operatoren en matched controls voor een eerlijke vergelijking; historische instellingen blijven ongewijzigd in H. Pas na specification freeze Cursor-implementatie: manifest.json, dependency_dag.json, geometry_audit.json, spectrum.csv, all_roots.csv, convergence.csv, gate_report.json, blind_prediction.json + SHA-256, reveal_report.json, PDF-rapport via PDF Visualizer v0.2.1 waar beschikbaar. Registreer reference/Intel Arc DD32 (of CUDA) gescheiden, stopcriteria, runvolgorde, outputhashes en commit; selecteer geen family-ID zonder catalog-audit. SST-Lean start parallel met L01–L04, L07–L09; L05–L06 daarna. L10–L11 wachten op fysische afleiding.

Koppeling met bestaande [SST Research](https://chatgpt.com/space/page_6b1067e312308191bc89206640f97989), [D0 — Provenance & Circularity Audit](https://chatgpt.com/space/page_51e1487cd1148191a894520c55480861), [D1 — Translational Inertia](https://chatgpt.com/space/page_5c2e667d49a08191ae547d8c27946647), [Research Decision Log](https://chatgpt.com/space/page_201cd6c75a988191862982058d50c7a5) en [Evidence Registry](https://chatgpt.com/space/page_cec90c447f988191b358a720f49f4eaf). Deze child Pages zijn niet gewijzigd; bovenstaande tranche is een uitbreiding van het mastercontract. Geen nieuwe fysische gate vrijgegeven.

**Bronnen en begrenzing:** eerdere gesprekken 10–11 december 2026 over ideal.txt, RouteB_BEM en Ruban; v9.3-bronfragmenten opnieuw gecontroleerd in de library (constants, fallback, fit/root/contact-configuratie); historische BEM-uitkomsten en Ruban-bound uit teruggevonden eerdere audit, niet opnieuw uit de volledige ZIP geverifieerd. De exact bedoelde 0,08–0,09%-output, exacte BEM-operatoren, ΔF_pair-definitie, N_soft/V_soft, bronhashes en actuele seedprovenance ontbreken nog voor een reproduceerbare onafhankelijke run. De bronverwijzingen van §8 blijven geldig. Voor de conventionele EM-definitie en ropelength/geometry, aanvullend:

```latex
\bibitem{CantarellaKusnerSullivan2002} J. Cantarella, R. B. Kusner and J. M. Sullivan (2002), \emph{On the minimum ropelength of knots and links}, Inventiones Mathematicae 150, 257--286. doi:10.1007/s00222-002-0234-y.
\bibitem{NISTCODATA} NIST, \emph{2022 CODATA Recommended Values of the Fundamental Physical Constants}, https://physics.nist.gov/cuu/Constants/.
\bibitem{Jackson1999} J. D. Jackson (1999), \emph{Classical Electrodynamics}, 3rd ed., Wiley.
```

Analogie: als je de gewenste uitkomst al in de maatlat hebt gegraveerd, kan een perfecte meting de theorie niet bewijzen. Ruban is een nieuwe vorm van het te meten voorwerp; de meetlat en de regels moeten eerst onafhankelijk worden vastgelegd.


**Status: OPEN — eerst uitvoeren · EXPLORATORY / NOT CERTIFIED**

Welke parameters zijn definities, kalibraties, postulaten of onafhankelijke inputs, en is de gekozen carrier een fysisch bruikbare fixed-state referentie?

# Afhankelijkheden en scope

Geen andere gate. D0 voedt D1–D4; een conditionele pilot mag alleen met gedocumenteerde legacy-inputs. Volledige onafhankelijke schaalclosure hoort bij D2.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte versies en bronlocaties. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn voorgestelde pilotcriteria tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

De horn-envelope-normalisatie gebruikt m_e; de identiteit die m_e teruggeeft is geen voorspelling. Verifieer mogelijke α-, ħ- en massaherkomst van v\*, r_c, F_swirl^max, Γ₀, ω_c en ρ_f in actuele Canon/Rosetta en A087, niet alleen op numerieke overeenkomst. Onderscheid r_c van lokale tube-radius.

```math
\rho_{\text{core}}=\frac{m_ec^2}{2\pi v_*^2r_c^3},\quad E_{\rm horn}=2\pi\rho_{\text{core}}v_*^2r_c^3=m_ec^2
```

# Subtaken

- [ ] Vind exacte Canon/Rosetta-versies en bronpassages; verifieer A087 en ρ_f Scaling Audit.

- [ ] Bouw directed acyclic graph (DAG) van symbolen, eenheden, waarden, bron en target-afhankelijkheid; markeer cycli en afgeleide identiteiten.

- [ ] Inventariseer seed, circulatie, core-profiel, topologie, randvoorwaarden en toestand; geometrie is geen rustbranch.

- [ ] Bevries toegestane inputs en verboden targets per downstream gate.

# Validatie en stopcriteria

- Elke gebruikte input heeft bron, versie, SI-eenheid, status en transitieve herkomst; ontbrekende herkomst expliciet OPEN.

- Geen onbehandelde target-cyclus in de vrijgegeven route; gekalibreerde inputs alleen in gelabelde conditionele pilot.

- Carrier-manifest reproduceerbaar met hash; rustbranch status expliciet; ontbrekende branch blokkeert D1-berekening.

**Stopregel:** Ontbrekende bron of onbekende seedstatus: OPEN/UNRESOLVED; blokkeer alleen afhankelijke claim. Geen massavoorspelling uit closure-gedefinieerde dichtheid.

# Work-prompt — theoretische afleiding

```text
Voer de provenance-audit uit op de actuele Canon/Rosetta, A087, ρ_f Scaling Audit en Workbench. Reconstrueer de dependency DAG, controleer dimensies en bewijs de circulariteiten algebraïsch. Label numerieke overeenkomsten zonder bron als vermoedelijke provenance. Definieer toegestane inputs voor D1 en D2 en beoordeel readiness; geen solver bouwen.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte versies en bronlocaties. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn voorgestelde pilotcriteria tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Na theoretische freeze: inspecteer lokale bestanden read-only, inventariseer gebruikte constanten en afgeleide relaties, maak reproduceerbare provenance-export met hashes en detecteer dependency-cycli. Verifieer seed-manifest en bestaande testregistratie; implementeer geen fysische solver in D0. Geen backend-PASS zonder uitvoering.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`PROVENANCE.md`, `parameter_dag.json`, `circularity_register.csv`, `seed_manifest.json`, `D1_READINESS.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.


D1 — Translational Inertia
**Status: OPEN — prioritaire afleiding; uitvoering na D0-readiness · EXPLORATORY / NOT CERTIFIED**

Leidt de constrained energie–impulsbranch van een finite-core Ruban Trefoil tot positieve isotrope translationele inertie met relativistisch juiste dimensieloze normalisatie?

# Afhankelijkheden en scope

D0: conditioneel vaste carrier en toegestane referentie-inputs. D2 en D3 zijn parallelle routes; D1 voedt D5.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte versies en bronlocaties. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn voorgestelde pilotcriteria tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

Euler-hydrodynamica en Kelvin-impuls gelden onder expliciete randvoorwaarden; identificatie van Kelvin-impuls als volledig canoniek momentum is te bewijzen. Rustbranch vereist P=0 en U=0, niet een willekeurige impulsverschuiving. Geen m_e, ρ_core of opgelegde Lorentzfactor in de inertienormalisatie.

```math
(M_I^{-1})_{ij}=\left.\partial_{P_i}\partial_{P_j}E_\star\right|_{\mathbf P=0},\quad \mathcal K=\frac{E_0}{c^2}M_I^{-1}\stackrel{?}{=}\mathbf1_3
```

# Subtaken

- [ ] D1.1 Work: leid E_hyd, Kelvin-impuls en randtermen af; definieer constrained variatie E−U·P.

- [ ] D1.2 Work: bepaal fysieke rustbranch en vaste invarianten; onderscheid seed van evenwicht.

- [ ] D1.3 Work: freeze stencil, foutbudget, onafhankelijke variabelen en stopcriteria.

- [ ] D1.4 Cursor: implementeer referentie; D1.5 afzonderlijke GPU-lane.

- [ ] D1.6 Cursor: 3D gemengde Hessiaan, resolutieladder N=128/256/512, h=0.01/0.005/0.0025 indien geldig; test λ=0.1,1,10.

- [ ] D1.7 Work: onafhankelijke audit; D1.8 registreer beslissing.

# Validatie en stopcriteria

- Rustbranch en continuation-residu ≤10⁻⁶ in vooraf gedefinieerde genormaliseerde norm; vaste topologie en circulatie.

- Positieve Hessiaan-eigenwaarden, oneven termen gerapporteerd; ε_K=||K−I||₂ ≤0.01 inclusief foutbudget; geen kunstmatige oriëntatiemiddeling.

- Laatste verfijningen ΔK ≤0.5% relatief of vooraf gedefinieerde absolute norm bij nabij nul; foutbudget ε_K ≤0.005; lane-overeenkomst ≤0.5% met overeenkomstige absolute variant.

- Euler-only rescaling: E,P,M_I ∝ λ en K invariant binnen bevroren foutbudget. Geen ruisgedomineerde tweede afgeleide.

**Stopregel:** Geen rustbranch of ongedefinieerd momentum: BLOCKED. Niet-convergent: UNRESOLVED. Robuuste K≠I: FAIL voor de geteste Euler-only kandidaat, niet voor iedere SST-uitbreiding. Bij K≈I: door naar onafhankelijke D2.

# Work-prompt — theoretische afleiding

```text
Leid E_hyd en I_K af, controleer dimensies en randtermen; specificeer variatie bij vaste circulatie en interne toestand, bestaan rustbranch, symplectisch/canoniek momentum en Hessiaan. Leid de dimensieloze K-test af inclusief Euler-schaal V²/c². Formuleer een preregistreerbare stencil, convergentieladder, onzekerheidsbudget en stopregels conform master-roadmap. Lever de volledige freeze-specificatie; geen solver.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte versies en bronlocaties. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn voorgestelde pilotcriteria tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Pas na D0-readiness en Work-freeze: bouw de constrained continuation en Hessiaan in beide lanes afzonderlijk; gebruik centrale ±h en vierhoeksstencils, N-ladder en domein/core-refinement. Test de dichtheidsrescaling; rapporteer energie, P, residualen, eigenwaarden, ε_K, oneven termen, numerieke fout en backendverschillen. Geen opgelegde Lorentzcorrectie of m_e-fit.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`DERIVATION.md`, `PROVENANCE.md`, `FALSIFIER_SPEC.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `continuation.csv`, `hessian.json`, `convergence.csv`, `scaling_audit.json`, `lane_status.json`, `VALIDATION.md`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.

**Status: OPEN — parallel na D0 · EXPLORATORY / NOT CERTIFIED**

Welke onafhankelijke dimensievolle respons bepaalt ρ_f, core/horn-schalen en energie-normalisatie zonder elektronobservabelen als terugkoppeling?

# Afhankelijkheden en scope

D0: parameter-DAG, schaal- en target-audit. D2 voedt D5 en D7. D1-scaling kan als controle worden hergebruikt.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte versies en bronlocaties. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn voorgestelde pilotcriteria tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

Uniforme Euler-dynamica is invariant onder gelijktijdige schaling van dichtheid en druk; een kinematische fit identificeert de absolute dichtheid niet. ρ_core is een horn-envelope-normalisatie en niet een lokale tubedichtheid. Legacy ρ_f=7.0×10⁻⁷ kg/m³ is een referentie, geen afgeleid resultaat.

```math
\rho_{\!f}\to\lambda\rho_{\!f},\quad p\to\lambda p,\quad E\to\lambda E,\quad \mathbf P\to\lambda\mathbf P
```

# Subtaken

- [ ] Reconstrueer eerdere ρ_f Scaling Audit Phase 2 en circulariteit.

- [ ] Inventariseer fysisch onafhankelijke responsen en constitutieve hypotheses; dimensionele rang/identificeerbaarheid.

- [ ] Leid kandidaatnormalisatie en onzekerheidspropagatie af; scheid horn en tube.

- [ ] Ontwerp scaling- en identificeerbaarheidstest inclusief negatieve controles.

# Validatie en stopcriteria

- Minstens één onafhankelijk gemeten of afgeleid dimensievol responsanker; geen transitieve fit aan m_e, e of ħ in een claim die deze voorspelt.

- Sensitivity/Jacobian-rank voldoende voor alle geclaimde vrije parameters; singular values en onzekerheidsintervallen gerapporteerd.

- Voorspel minstens één niet-gefitte respons; invariantieregime en geldigheidsgrens expliciet. Zonder onafhankelijke schaal: BLOCKED voor absolute closure.

**Stopregel:** Schaalsymmetrie niet gebroken, rank-deficiëntie of targetlek: geen absolute closure; splits hypotheses in volgende beslisronde.

# Work-prompt — theoretische afleiding

```text
Werk uitsluitend aan ρ_f Scaling Audit Phase 2 en onafhankelijke schaalidentificatie. Leid de scaling-symmetrie af, bepaal welke dimensievolle respons deze kan breken, geef alternatieve hypotheses en herkomst van de kandidaatparameters. Analyseer Jacobian-rank, eenheden, degeneraties en meetbaar onderscheid. Geen electron-target-fit; geen solver.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte versies en bronlocaties. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn voorgestelde pilotcriteria tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Na freeze: implementeer scaling-sweep, sensitivity/Jacobian-analyse en negatieve controles met onafhankelijke inputs. Vergelijk referentie/GPU voor relevante numerieke modellen; rapporteer singular values, correlaties en onzekerheden. Indien geen responsanker bestaat, rapporteer BLOCKED en produceer geen absolute massa.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`DENSITY_DERIVATION.md`, `SCALE_PROVENANCE.md`, `IDENTIFIABILITY_SPEC.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `scaling_sweep.csv`, `sensitivity.json`, `uncertainty.json`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.


**Status: OPEN — parallel na D0; volledige sector nog onbewezen · EXPLORATORY / NOT CERTIFIED**

Kan een expliciete torsie/shear-sector een goedgestelde, causale transversale mode en een consistente energie–impulsstructuur voortbrengen?

# Afhankelijkheden en scope

D0; D1 kan een concrete tekortkoming signaleren maar is geen verplicht bewijs voor theoretische voorbereiding. D3 voedt D5, D7 en relationele klok.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte versies en bronlocaties. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn voorgestelde pilotcriteria tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

Incompressibele Euler-druk is elliptisch; de gewone Euler-baseline bewijst geen universele eindige signaalsnelheid c. Een transversale constitutieve sector en Lorentz-compatibiliteit zijn hypotheses, niet gevolgen van een opgelegde swirl-clock.

```math
\omega^2(\mathbf k)\stackrel{?}{=}c_T^2|\mathbf k|^2+O(|\mathbf k|^4),\qquad c_T\stackrel{?}{=}c
```

# Subtaken

- [ ] Formuleer minimale actie/constitutieve wet met onafhankelijke coëfficiënten.

- [ ] Lineariseer rond achtergrond en finite-core; bepaal principal symbol, constraints, stabiliteit en dispersie.

- [ ] Leid energie, impuls, koppeling en limiet terug naar D1 af.

- [ ] Ontwerp plane-wave, mode- en anisotropietests; scheid fase-, groep- en frontvelocity.

# Validatie en stopcriteria

- Goedgesteld en stabiel lineair regime, energie positief waar vereist, geen verborgen forcing of handmatige Lorentzcorrectie.

- Afgeleide dispersie en propagation speed met onzekerheidsbudget; lage-k anisotropie en afwijking van c binnen vooraf bevroren pilot/empirische grenzen.

- Torsiesector draagt consistent bij aan E en P zonder dubbel tellen; toets herstelde K afzonderlijk. Geen c-predictie als c reeds constitutief is ingevoerd.

**Stopregel:** Geen goedgestelde actie of niet-afgeleide energie/impuls: BLOCKED. Instabiliteit of convergente incompatibiliteit: FAIL voor kandidaat.

# Work-prompt — theoretische afleiding

```text
Onderzoek de ontbrekende torsie/shear-sector. Stel minimale hypotheses op, leid Euler-limiet, principal symbol, karakteristieke snelheden, energie en momentum af. Scheid c als empirisch postulaat van c als te voorspellen schaal. Definieer tests voor stabiliteit, anisotropie, dispersie en D1-koppeling. Geen uitbreiding als bewezen presenteren.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte versies en bronlocaties. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn voorgestelde pilotcriteria tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Pas na goedgekeurde actie en freeze: implementeer lineaire mode/propagatiepilot en plane-wave controles, convergentie in k, dt en grid; aparte CPU/GPU-lanes. Rapporteer snelheden, spectra, groei/demping, energiebalans en afwijking van de afgeleide dispersie. Geen c-fitting achteraf.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`TORSION_ACTION.md`, `DISPERSION_DERIVATION.md`, `PROPAGATION_SPEC.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `spectra.csv`, `mode_checks.json`, `energy_balance.csv`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.

**Status: OPEN — theoretische voorbereiding na D0; absolute actieclosure nog BLOCKED · EXPLORATORY / NOT CERTIFIED**

Bestaan onafhankelijke dynamische modeparen en een fysisch afgeleide actievariabele, en kan kwantisatie worden verklaard zonder ħ als verborgen target?

# Afhankelijkheden en scope

D0: provenance en fixed-state carrier; D2 indien dimensievolle actie-normalisatie nodig is. D4 voedt D6, D7 en relationele klok. D3 is nodig voor claims over een extra torsiemode.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

De klassieke actievariabele is een conditionele Hamiltoniaanse constructie; een numerieke J_proxy≈ħ uit m_e-afhankelijke ρ_core bewijst geen actiequantisatie. Twee frequenties of een torusparametrisatie bewijzen geen onafhankelijke Euler-eigenmodi. De fysieke symplectische structuur kan degenereren door constraints of gauge; reduceer eerst.

```math
J_i=\frac{1}{2\pi}\oint_{\gamma_i}p_i\,dq_i,\qquad J_i\stackrel{?}{=}n_i\hbar
```

# Subtaken

- [ ] Leid de relevante actie en gereduceerde symplectische vorm af; identificeer Poissonstructuur en Casimirs.

- [ ] Lineariseer rond de vaste carrier; scheid nulmodi, gauge, degeneraties en echte eigenmodi.

- [ ] Construeer onafhankelijke canonieke modeparen, cycles en acties; test adiabatische invariatie.

- [ ] Onderzoek kwantisatiemechanisme afzonderlijk; maak niet-kwantiserende klassieke negatieve controle.

# Validatie en stopcriteria

- Gereduceerde 2-vorm heeft juiste rank en eenheden; modeparen hebben onafhankelijke eigenvectoren en convergente frequenties.

- J-eenheid J·s en behoud onder adiabatische perturbatie binnen bevroren onzekerheidsbudget; controleer fase- en normalisatieconventie inclusief 2π.

- Kwantiseringsregel volgt uit expliciete dynamiek/topologie en boundary conditions, niet opgelegde ħ. Zonder regel: actiepilots mogelijk, absolute kwantisatie BLOCKED.

**Stopregel:** Ongedefinieerde fase-ruimte of niet-geïsoleerde branch: BLOCKED. Afhankelijke/kunstmatige modeparen: FAIL voor geteste kandidaat. Klassiek J-behoud is geen quantum-PASS.

# Work-prompt — theoretische afleiding

```text
Audit A087 action-proxy, oudere torus- en klokideeën. Leid symplectische reductie en eigenmodeprobleem af, identificeer onafhankelijke cycli en actie-integralen. Scheid klassieke adiabatische invarianten, kwantisatiehypothese en empirische ħ. Definieer rank-, spectral- en adiabatische tests met negatieve controles. Lever freeze; geen solver.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Na freeze: implementeer onafhankelijke eigenmodeberekening en modale projectie, check symplectische rank, residualen, nulmodi en mode-overlap. Test adiabatische actie-invariantie bij meerdere perturbaties en resoluties; beide lanes gescheiden. Geen actie herschalen naar ħ; rapporteer ontbreken van kwantisatie als BLOCKED.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`ACTION_DERIVATION.md`, `MODE_SPEC.md`, `QUANTIZATION_HYPOTHESES.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `eigenspectrum.csv`, `mode_overlap.json`, `action_convergence.csv`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.

**Status: BLOCKED — D1, D2 en D3 · EXPLORATORY / NOT CERTIFIED**

Kan één onafhankelijk genormaliseerde carrier zowel rustenergie als alle translationele inertie-eigenwaarden van het elektron voorspellen?

# Afhankelijkheden en scope

D1: gevalideerde inertie; D2: onafhankelijke absolute dichtheid en schalen; D3: volledige energie–impulssector. D5 voedt D8 en D9.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

E₀/c² is een mass-equivalentiebenchmark, niet een bewijs van dynamische inertie. E_horn=m_ec² uit de bestaande horn-closure is algebraïsch circulair. Geen m_e-afhankelijke ρ_core, r_c of andere transitief gekalibreerde parameter in een absolute voorspelling; verifieer D0.

```math
m_E=\frac{E_0}{c^2},\qquad m_{I,i}=\lambda_i(M_I),\qquad m_E\stackrel{?}{=}m_{I,i}\stackrel{?}{=}m_e
```

# Subtaken

- [ ] Controleer vrijgave D1–D3 en provenance; bevries onafhankelijke parameters.

- [ ] Integreer volledige rustenergie en canoniek momentum zonder dubbel tellen; leid onzekerheidspropagatie af.

- [ ] Voorspel m_E en drie inertie-eigenwaarden vóór revealed-vergelijking; voer shape- en schaalcontroles uit.

- [ ] Vergelijk met onafhankelijk empirisch referentiekader na freeze; bewaar afwijkingen en covariantie.

# Validatie en stopcriteria

- Geen direct of transitief m_e-fit; alle dimensievolle inputs onafhankelijk geprovenieerd.

- Positieve inertie, E–P consistent, m_E en m_I consistent binnen gecombineerd vooraf vastgesteld onzekerheidsbudget.

- Alle voorspellingen vergeleken met m_e inclusief empirische onzekerheid en theoretisch foutbudget; een ruime pilotmatch is geen precisiecertificering.

**Stopregel:** Elke ontbrekende prerequisite of targetlek: BLOCKED. Convergente afwijking buiten bevroren budget: FAIL; geen r_c of ρ_core terugfitten.

# Work-prompt — theoretische afleiding

```text
Controleer eerst D1–D3 evidence; indien niet vrijgegeven, lever alleen blockeranalyse. Leid totale rustenergie en inertie uit dezelfde actie af, inclusief schaal- en onzekerheidspropagatie. Preregistreer absolute massa- en inertievoorspelling zonder m_e-fit of horn-normalisatie. Leg reveal-protocol vast; geen solver.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Na vrijgave: gebruik onafhankelijke gefixeerde parameters; bereken E₀ en M_I in twee lanes, convergentie en uncertainty propagation. Schrijf voorspellingen en hash vóór reveal. Vergelijk pas met target volgens protocol; geen achteraf tuning. Controleer targetlek door parameter-DAG.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`MASS_DERIVATION.md`, `INDEPENDENT_INPUTS.json`, `MASS_PREDICTION_SPEC.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `blind_predictions.json`, `mass_uncertainty.json`, `revealed_comparison.json`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.

**Status: BLOCKED — D4 · EXPLORATORY / NOT CERTIFIED**

Volgen spin-½ en fermionische exchange-statistiek uit de configuratieruimte en kwantisatie van SST-carriers, in plaats van uit aangenomen spinorregels?

# Afhankelijkheden en scope

D4: fysische gereduceerde configuratieruimte en kwantisatie. D6 voedt D8 en D9. Een klassieke topologische pilot mag slechts als conditionele voorbereiding worden gelabeld.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

Knooptype, heliciteit, writhe en mechanische twist zijn niet gelijk aan quantumspin. Een 4π-holonomie alleen bewijst geen fermionstatistiek. Onderzoek afzonderlijk de rotatiegroep, dubbeldekking, twee-carrier exchange en fysieke quantization sector.

```math
\widehat{\mathbf S}^{\,2}\stackrel{?}{=}\frac34\hbar^2,\quad S_z\stackrel{?}{=}\pm\frac{\hbar}{2},\quad \Psi_{\rm exchange}\stackrel{?}{=}-\Psi
```

# Subtaken

- [ ] Definieer fysieke configuratieruimte modulo redundante parametrisatie en symmetrieën.

- [ ] Bereken homotopieklassen van 2π/4π rotatielussen en exchange-lussen van twee identieke carriers.

- [ ] Leid representatie/holonomie en spinoperatoralgebra uit de kwantisatie; toets sectorselectie.

- [ ] Ontwerp geometrische en algebraïsche controles, waaronder unknot/bosonische referentie waar zinvol.

# Validatie en stopcriteria

- Rotatie- en exchange-lussen goed gedefinieerd en topologisch onafhankelijk van mesh/parametrisatie; convergente holonomie indien numeriek.

- Spinoperator voldoet aan juiste commutatoralgebra en spectrum; 2π/4π en exchange afzonderlijk getoetst.

- Fermionsector wordt fysisch geselecteerd; teken of ħ/2 niet in boundary conditions geforceerd zonder verklaring. Geen spin-PASS uit een klassieke animatie.

**Stopregel:** D4 ontbreekt of geen fysieke sectorselectie: BLOCKED. Topologie- of spectrumtegenvoorbeeld: FAIL voor kandidaat.

# Work-prompt — theoretische afleiding

```text
Na D4-readiness: leid configuratieruimte, rotatie- en exchange-topologie, kwantisatiesector en spinoperator af. Bewijs of weerleg dat de benodigde representatie uit de dynamica volgt. Scheid 4π-holonomie van exchange en spin-statistics. Definieer reproduceerbare topologische en spectrale tests; geen solver.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Na freeze: implementeer lussen, transport/holonomie, symmetrie- en topologiechecks, numerieke spectra en mesh-convergentie. Gebruik negatieve controles en aparte lanes waar numerieke berekeningen relevant zijn; geen ingecodeerd minteken als uitkomst. Markeer analytische bewijsverplichtingen apart.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`CONFIGURATION_SPACE.md`, `ROTATION_EXCHANGE_PROOF.md`, `SPIN_SPEC.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `loop_manifest.json`, `holonomy.csv`, `spin_spectrum.json`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.

**Status: BLOCKED — D2, D3 en D4 · EXPLORATORY / NOT CERTIFIED**

Kan SST een fysische geconserveerde elektrische stroom, Gauss-flux en absolute elektromagnetische koppeling afleiden zonder e of α vooraf te gebruiken als fit?

# Afhankelijkheden en scope

D2: onafhankelijke schalen; D3: causale veldsector; D4: actie en modale structuur. D7 voedt D8 en D9.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

Een vorticiteits- of heliciteitsmapping is een hypothese, geen bewijs van elektrische lading. De Maxwell-limiet is een externe referentie. Charge conservation en de absolute SI-normalisatie zijn twee aparte bewijsverplichtingen. E·B=0 of een visuele veldanalogie bewijst geen netto lading.

```math
\partial_t\rho_q+\nabla\cdot\mathbf j=0,\qquad Q=\int_V\rho_q\,dV\stackrel{?}{=}\epsilon_0\oint_{\partial V}\mathbf E\cdot d\mathbf A
```

# Subtaken

- [ ] Leid een veldactie, symmetrie en conserved current af; specificeer fysieke dimensies.

- [ ] Leid Gauss-flux, netto Q en teken uit de carrier; test chirality/sign reversal zonder aanname dat chirality lading is.

- [ ] Bepaal onafhankelijke EM-normalisatie en Maxwell-limiet; toets veldpropagatie.

- [ ] Ontwerp flux-, continuity-, domein- en far-field-tests met neutrale en tegengestelde controles.

# Validatie en stopcriteria

- Continuity-residu en flux/volume-consistentie convergeren naar vooraf gefixeerde tolerantie; domein- en randtermcontrole.

- Niet-nul Q en teken reproduceerbaar en onafhankelijk van discretisatie; neutral control heeft nul netto Q binnen foutbudget.

- Absolute SI-lading en koppeling zonder e/α-fit; Maxwell-limiet en c-compatibiliteit getest. Topologische integer alleen geeft geen Coulomb-normalisatie.

**Stopregel:** Geen conserved current, onafhankelijke schaal of veldactie: BLOCKED. Robuuste Q=0 voor kandidaat-elektron of incompatibele Maxwell-limiet: FAIL voor geteste mapping.

# Work-prompt — theoretische afleiding

```text
Controleer D2–D4 evidence. Leid veldactie, conserved current, Gauss-wet en onafhankelijke SI-normalisatie af. Onderzoek alternatieve neutrale/geladen carriers en tekenmechanisme. Stel Maxwell-limiet, domein/flux-tests en absolute target-reveal op. Label onbewezen EM-mappings HYP; geen solver.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Na vrijgave en freeze: implementeer afgeleide velden en stromen, discrete continuïteits- en fluxdiagnostiek, far-field en domeinconvergentie in beide lanes. Test neutrale en sign-reversed controls. Rapporteer absolute Q alleen bij geldige normalisatie; geen e of α als fit.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`EM_ACTION.md`, `CURRENT_DERIVATION.md`, `CHARGE_NORMALIZATION.md`, `EM_FALSIFIER_SPEC.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `charge_flux.csv`, `continuity_residual.csv`, `far_field.json`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.

**Status: BLOCKED — D5, D6 en D7 · EXPLORATORY / NOT CERTIFIED**

Volgt het magnetisch moment, inclusief teken, g-factor en eventuele anomalie, uit dezelfde carrier en afgeleide fysische stroom zonder magnetische kalibratie?

# Afhankelijkheden en scope

D5: onafhankelijke massa/inertie; D6: fysische spinoperator en kwantisatie; D7: fysische elektrische stroom en EM-normalisatie. D8 voedt D9.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

De magnetische dipoolintegraal geldt voor een gelokaliseerde stationaire stroom. De spin–momentrelatie is de externe benchmark. Gebruik de Bohr-magneton of gemeten g-factor uitsluitend bij de onafhankelijke vergelijking; deze mogen de stroom, spin of energie niet normaliseren.

```math
\boldsymbol\mu=\frac12\int \mathbf x\times\mathbf j\,d^3x,\qquad \boldsymbol\mu_e=-g_e\frac{e}{2m_e}\mathbf S,\qquad a_e=\frac{g_e-2}{2}
```

# Subtaken

- [ ] Leid stroomintegraal en zwakveldrespons uit dezelfde EM-actie af; verifieer SI-eenheden A·m².

- [ ] Bereken μ-vector, spinprojectie, teken en g-ratio zonder fit; controleer richting en symmetrie.

- [ ] Test dipool-far-field, origin independence bij gelokaliseerde stationaire stroom en de zwakveldlimiet.

- [ ] Scheid leading g≈2 van anomalie a_e; leid een eventuele correctieterm af en preregistreer de absolute vergelijking.

# Validatie en stopcriteria

- Stroomcontinuïteit en lokalisatie uit D7 behouden; moment convergeert bij core- en domeinverfijning.

- Directe stroomintegraal en energie-afgeleide −∂E/∂B in zwakveldregime komen overeen binnen vooraf gefixeerd foutbudget.

- Correcte tekenrelatie en g-tensor; isotropie waar geëist. Voorspelling van g en a_e afzonderlijk getoetst aan onafhankelijk referentiekader; g≈2 is geen anomalieclosure.

- Geen herfit van massa, lading, spin of stroomnormalisatie na reveal.

**Stopregel:** Ontbrekende stroom, spin of massa: BLOCKED. Convergente afwijking: FAIL voor betreffende kandidaat. Onvoldoende resolutie voor anomalie: UNRESOLVED; geen precisie-PASS.

# Work-prompt — theoretische afleiding en audit

```text
Controleer D5–D7 evidence. Leid μ uit de fysische stroom en onafhankelijk uit de energie-respons op een zwak testveld af. Definieer spinprojectie, g-tensor, teken, leading-order limiet en kandidaatmechanisme voor de anomalie. Leg onafhankelijke target-vergelijking, dimensies en onzekerheden vast; geen solver en geen aangenomen g=2.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Na vrijgave: implementeer stroomintegraal en zwakveld-respons, extrapoleer B→0, verfijn domein en core en check sign reversal en symmetrie. Voer beide lanes uit. Rapporteer μ, g-tensor, anomalie en foutbudget; hash voorspellingen vóór reveal. Geen magneton- of g-fit.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`MAGNETIC_DERIVATION.md`, `MOMENT_RESPONSE_SPEC.md`, `ANOMALY_HYPOTHESIS.md`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `moment_convergence.csv`, `weak_field_response.csv`, `g_tensor.json`, `blind_predictions.json`, `revealed_comparison.json`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.


**Status: BLOCKED — D5–D8 en transitieve prerequisites · EXPLORATORY / NOT CERTIFIED**

Voorspelt één en dezelfde bevroren SST-carrier met één onafhankelijke parameterset alle vier elektronobservabelengroepen, zonder targetlekken of retrospectieve modelkeuzes?

# Afhankelijkheden en scope

D5: massa/inertie; D6: spin/statistiek; D7: lading/EM; D8: magnetisch moment. Alle transitieve gates D0–D4 moeten per claim aantoonbaar zijn vrijgegeven.

Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.

# Fysische basis en hypothese

Een deel-PASS of numerieke overeenstemming is geen volledige Electron Closure. Empirische referenties zijn externe targets; een bekende literatuurwaarde kan niet werkelijk blind worden gemaakt voor een onderzoeker die deze al kent. Gebruik daarom vooraf bevroren voorspellingen, onafhankelijke verificatie en waar mogelijk verborgen holdout-cases; noem dit preregistratie of quasi-blind als volledige blindering ontbreekt.

```math
\Delta_i=y_i^{\rm pred}-y_i^{\rm ref},\qquad \mathbf C_\Delta=\operatorname{Cov}(\mathbf y^{\rm pred}-\mathbf y^{\rm ref})
```

# Subtaken

- [ ] Audit alle D0–D8 manifests, versies, hashes, bewijsclaims en lane-statussen; herleid targets transitief.

- [ ] Freeze één model, seedstrategie, parameter-DAG, runvolgorde, tolerantiebeleid en voorspellingen; kies onafhankelijke referenties en holdout-cases vóór reveal.

- [ ] Reproduceer runs en vergelijk referentie/GPU afzonderlijk; check onzekerheden, covarianties, systeemfouten en multiple comparisons indien relevant.

- [ ] Voer onafhankelijke evidence-audit uit; classificeer per observabele en publiceer ook negatieve of onbesliste resultaten.

# Validatie en stopcriteria

- Alle prerequisite-claims onderbouwd, geen onopgeloste circulariteit of target-afhankelijke fit in onafhankelijke claims.

- Één gemeenschappelijke bevroren parameterset, alle vier observabelengroepen en vooraf bepaalde gecombineerde foutbudgetten; criteria niet versoepeld na resultaat.

- Beide numerieke lanes daadwerkelijk uitgevoerd waar vereist; onuitgevoerde lane BLOCKED. Analytische claims vereisen bewijs, niet alleen tests.

- Alle voorspellingen, logs, referentiedata en manifest-hashes reproduceerbaar; onderscheid pilot, gedeeltelijke closure en volledige certificering.

**Stopregel:** Een ontbrekende afhankelijke gate of niet-uitgevoerde vereiste lane: BLOCKED voor volledige closure. Robuuste strijdigheid: FAIL voor betreffende claim. Onvoldoende precisie: UNRESOLVED.

# Work-prompt — theoretische afleiding en audit

```text
Voer uitsluitend onafhankelijke eindcertificeringsaudit uit nadat D5–D8 zijn vrijgegeven. Controleer transitieve parameter-DAG, versieconsistentie, reproduceerbaarheid, onafhankelijke target-referenties, onzekerheden en blind/revealed-protocol. Vergelijk vier observabelengroepen zonder herfit; lever claim-by-claim bewijs- en blockerregister plus certificeringsbesluit. Als prerequisites ontbreken: alleen readiness-audit, geen certificering.
Gebruik de [master-roadmap](https://chatgpt.com/space/page_51c13d2e2f2c81919561ff3bdb085523) als inhoudelijk contract. Canon en Rosetta bepalen definities; verifieer exacte bronversies. VAST, DEF, POST, COND, HYP, CAL en OPEN blijven afzonderlijk. Werk uitsluitend aan deze tranche; geen wijzigingen aan Canon of andere gates. Alle drempels zijn pilotvoorstellen tot expliciete specification freeze. PASS alleen voor uitgevoerd bewijs, FAIL voor robuuste strijdigheid, BLOCKED voor ontbrekende prerequisites, UNRESOLVED voor onvoldoende bewijs.
Lever de hieronder genoemde theoretische deliverables en een readiness-beslissing op. Stop vóór implementatie.
```

# Cursor-prompt — toekomstige implementatie

```text
Na vrijgave: verifieer manifests en hashes, reproduceer bevroren runs per lane en maak machineleesbare vergelijking volgens het preregistratieprotocol. Registreer alle mislukte runs, missing evidence en targetlekken. Wijzig geen model of criteria; geen PASS uit smoke-tests. Laat de onafhankelijke certificeringsbeslissing aan Work en menselijke review.
Werk in `C:\workspace\projects\SST-Workbench`; inspecteer catalog_index.json en family_hierarchy.json voordat een family-ID wordt gekozen. Hergebruik Framework v1.1.2, Euler Trajectory Generator v0.4.0 en bevroren Ruban Trefoil waar van toepassing. Geen automatische push. Behoud gescheiden Python/C++-referentie en Intel Arc/NVIDIA CUDA (dd32 waar ondersteund); niet-uitgevoerde lane nooit PASS. Bevries specificatie en acceptance criteria vóór code; afwijkingen als blocker, geen stilzwijgende herfit. Registreer commit, seed, framework, input/output SHA-256, run.cmd, logs, onzekerheden en blind/revealed-status. Deze prompt is een toekomstige taak, niet reeds uitgevoerd.
```

# Deliverables en overdracht

`CERTIFICATION_PROTOCOL.md`, `frozen_model_manifest.json`, `ACCEPTANCE_CRITERIA.json`, `CURSOR_TASK.md`, `prediction_commitment.json`, `reference_manifest.json`, `reproduced_runs.json`, `claim_evidence_matrix.csv`, `CERTIFICATION_REPORT.md`, `DECISION_RECORD.md`

Work → expliciete freeze-beslissing → Cursor → onafhankelijke Work-audit → Evidence Registry → Research Decision Log. Geen taak is gestart door deze Page aan te maken.


