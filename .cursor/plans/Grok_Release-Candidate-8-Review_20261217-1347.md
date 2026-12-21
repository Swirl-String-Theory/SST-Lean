> **Plan hygiene (2026-12-21):** RC8 review below is accepted evidence. Proposed RC9 stories (S0–S8) were executed as research contracts / RC10 proof stories — see checkoffs at the end of this file. Not a Lean execution plan; do not treat G7–G9 as PASS.

> From: https://grok.com/c/eac487d0-75e0-4271-95fd-7bbfb781d734?rid=98ce4407-c577-4a5e-89de-6161715585fd

# you asked

message time: 2026-12-16 18:10:20

release candidate 8 revieuwen

---

# grok response

**RC8 Review — SST-Lean v0.3.1-RC8 (Checkpoint B promotion)**

### Status summary

| Item | Value |
|------|-------|
| **Release** | `v0.3.1-RC8` (series package) |
| **Parent** | `v0.3.1-RC7` |
| **Promoted from** | `v0.3.1-RC8-CHECKPOINT-B` (receipt `4cda541d…`) |
| **Scientific status** | `EXPLORATORY_NOT_CERTIFIED` |
| **RELEASE_QUALIFIED** | `false` |
| **WORKING_BASELINE_ACCEPTED** | `false` |
| **CURRENT_RELEASE** | remains `v0.3.1-RC6.5.2` (not advanced) |
| **Allocation** | `ALLOCATED_SERIES_PACKAGE` only |

This is a **research packaging / Checkpoint B promotion**, not a formal release. Owner decision was `KEEP_VERIFIED` + `RC8_EXECUTE`.

### What passed (G0–G6)

- **LEAN_BUILD**, **KERNEL_REPLAY**, **AXIOM_AUDIT**, **REGISTRY_AUDIT**: PASS  
- **Platform certification**: Linux + Windows PASS (Darwin NOT_RUN)  
- **Python tests**: 161 / 161 (both source and review)  
- **Isolated Python regressions**: PASS  
- **Numerical validation** (CPU binary64): PASS (hopf, rc8_finite_core, ruban family)  
- **Declarations**: 1630  
- **Modules**: 107  
- **Source fingerprint**: `8ed26bc877bcdd4a46b7d7895ed19269fdbebd1cf91358b8cc97c58c9959e84d`  
- **Mathematical fingerprint**: `d2775cc753a7248293c92df3501edbcf431022a00a2e996b1aa298fa5795080e`

Dual-platform certificates exist and match the Checkpoint B receipt. Component archives are byte-identical to Checkpoint B.

### Scope of the work (Stories 7–10)

RC8 keeps the exact Checkpoint A ITG overlay on the RC7 mathematical parent and adds:

- **Story 7 (P0)**: Field certificate packaging for Ruban finite-core endpoints (ContDiff, compact support, div-free, circulation = Γ) with concrete phase constructors (native / angular / arclength).
- **Story 8 (A1–A7)**: Whole-space Biot–Savart velocity (`u = (1/4π) ∫ ω × (x−y)/‖x−y‖³`), convolution representation, derivative transfer without differentiating the singular kernel. 116 new declarations under existing `SST_T015`.
- **Story 9 (B1–B5)**: Exact finite-core helicity. Endpoints give `Γ²(m−6)` for native, angular and equal-arclength cases. Strand-current identity, pairwise linking, absolute integrability and self-realization closed.
- **Story 10**: Independent numerical diagnostics (CPU). Two routes (spatial + profile-pair) agree to high precision; largest scaled spatial helicity error ~0.013, profile-pair errors < 2·10⁻⁴. Cartesian diagnostics (curl recovery, divergence, Stokes, far-field decay) all healthy. Zero and sign-reversed circulation behave correctly.

Story 11 is the packaging / Checkpoint B seal itself.

### Open / NOT_RUN items (important)

| Gate / item | Status |
|-------------|--------|
| **G5 physical closure** | UNRESOLVED (independent α / mass / twist / Route-B routes still TARGET_DEPENDENT or UNRESOLVED) |
| **G7** Independent review | NOT_RUN |
| **G8** Workbench numerical parity | NOT_RUN |
| **G9** Empirical validation | NOT_RUN |
| GPU / CUDA / Intel Arc / SYCL | NOT_RUN |
| Scientific certification | Explicitly exploratory |

G5 audit *execution* passed, but the independent physical routes and closure remain open. This is correctly reflected in the acceptance metadata.

### Axioms & foundations

Only the three allowed classical foundations appear:

- `propext`
- `Classical.choice`
- `Quot.sound`

Axiom audit and reverse coverage are clean (0 unclassified, 0 unsafe, 0 unexplained public theorems).

### Packaging quality

- Clear separation of SOURCE / REVIEW / CERTIFICATION_EVIDENCE / NUMERICAL_EVIDENCE / COMPLETE.
- SHA-256 digests consistent across ACCEPTANCE, EXPORT_INDEX, CHECKPOINT_B_RECEIPT and SHA256SUMS.
- Reproducibility instructions present (`REPRODUCE.md`).
- Decision records (`RC8_KEEP_VERIFIED_EXECUTE.json` etc.) are explicit about what is and is not authorized.
- Restrictions are well-stated: no new theorem families beyond authorized scope, no toolchain changes, no PASS claims for unexecuted platforms, no publication without separate authorization.

### Overall assessment

**Strong engineering and formal-methods hygiene.**  
The Lean kernel checks, dual-platform certification, registry discipline, and numerical diagnostics are solid. The finite-core field → Biot–Savart → exact helicity chain (Stories 7–9) plus independent CPU diagnostics (Story 10) form a coherent research increment on top of the verified RC7 + ITG Checkpoint A base.

**Not yet a scientific release.**  
G5 physical closure, independent review (G7), Workbench parity (G8) and empirical validation (G9) are still open. The package correctly refuses to claim `RELEASE_QUALIFIED` or advance the working baseline.

**Recommendation**

- Accept as **research series package / Checkpoint B** (as already done).
- Do **not** treat as production or scientifically certified.
- Next logical steps for RC9 (Electron Closure) should keep the same discipline: explicit decision records, no silent baseline advance, and G7–G9 only when real independent evidence exists.

If you want a deeper dive into a specific story (e.g. the helicity proofs, the Biot–Savart analytic route, or the numerical error tables), say which one.

---

# you asked

message time: 2026-12-16 18:30:20

Gebruik SST-Lean v0.3.1-RC8 als bevroren mathematische baseline voor een nieuwe theoretische onderzoekstranche richting RC9 Electron Closure.
Voer geen herhaling van de algemene releaseaudit uit. Richt het onderzoek op nieuwe mathematische consequenties van de daadwerkelijk bewezen RC8-resultaten.
1. Beschikbare mathematische fundamenten
Gebruik in het bijzonder:
T015: whole-space Biot–Savart velocity en exacte finite-core heliciteit.
T036: Ruban finite-core geometrie, Piola-transformatie, circulatie, winding en framecovariantie.
T054: algemene intrinsieke torusknooptwist.
T055: vierde-orde-expansie met rigoureuze zesde-orde-restterm.
T056: algemene native torus linking.
T057: conditionele poloidal gear-symmetrie.
T058: gyromagnetische current-moment no-go en correctiecriterium.
T059: conditionele geometrische anomaliecoëfficiënten.
Inspecteer de daadwerkelijke theorem-statements, definities en hypotheses in de Lean-broncode.
2. Onderzoekslijn A — Hydrodynamische massa en inertie
Onderzoek of het bewezen Biot–Savart-snelheidsveld kan worden gebruikt voor een constructieve afleiding van:
Totale kinetische energie.
Energiedichtheid.
Een hydrodynamische massakandidaat.
Effectieve translationele inertie.
Massaschaling met geometrische parameters en circulatie.
Een eventuele relatie tussen heliciteit en energie.
Maak expliciet onderscheid tussen energie-equivalente massa en daadwerkelijk afgeleide inertiële massa.
Gebruik de elektronmassa niet als kalibratieparameter.
3. Onderzoekslijn B — Impulsmoment en spin
Onderzoek:
Eindigheid en definitie van het hydrodynamisch impulsmoment.
Afhankelijkheid van winding, geometrie en circulatie.
Intrinsiek versus extrinsiek impulsmoment.
Mogelijke rol van heliciteit bij spin-achtige observabelen.
Welke aanvullende structuur nodig is voor spin-1/2 en fermionische statistiek.
Identificeer hydrodynamische heliciteit niet automatisch met quantumspin.
4. Onderzoekslijn C — Magnetisch moment en gyromagnetische factor
Gebruik T058 als harde mathematische restrictie.
Onderzoek welke fysisch gemotiveerde niet-proportionele ladingsstromen en impulsdichtheden de klassieke g=1-beperking kunnen doorbreken.
Onderzoek:
Axiale en poloïdale stroomcomponenten.
Interne circulatie.
Twistafhankelijke stroommomenten.
Verschillen tussen ladings- en energietransport.
Eventuele elektromagnetische koppelingen aan het finite-core veld.
Leid kandidaatcorrecties af zonder g≈2 of de elektronanomalie als fitdoel te gebruiken.
5. Onderzoekslijn D — Dynamische realiseerbaarheid
Onderzoek welke aanvullende voorwaarden nodig zijn om het bewezen RC8-snelheidsveld te interpreteren als een fysisch realiseerbare vortexconfiguratie.
Analyseer:
Stationaire Euler-compatibiliteit.
Travelling-wave-oplossingen.
Relatieve evenwichten.
Drukreconstructie.
Vorticiteitstransport.
Energie-heliciteitsrelaties.
Windingselectie vanuit variatieprincipes of dynamische vergelijkingen.
Verwar de bewezen div- en curl-identiteiten niet met een bewezen Euler-oplossing.
6. Onderzoekslijn E — Algemene torusknopen
Werk de ontbrekende mathematische stappen uit voor:
Algemene T(p,q)-reach of veilige tubular radius.
Uniforme gescheidenheid van geroteerde ribbons.
Meridionale linking.
SL=m−pq.
Eventuele generalisatie van de RC8-heliciteitsformule naar H=Γ²(m−pq).
Behandel de laatste formule als te bewijzen kandidaat, niet als bestaand RC8-resultaat.
Draag T(2,3)-certificaten niet zonder bewijs over naar T(3,2).
7. Onderzoekslijn F — Geometrische alpha en anomalie
Analyseer de discrepantie tussen de T059-geometrische tweede-orde-coëfficiënt en de in RC8 opgenomen QED-benchmark.
Onderzoek of aanvullende, onafhankelijk gemotiveerde hydrodynamische of geometrische bijdragen de discrepantie kunnen verklaren.
Geen retrospectieve parameterfitting.
Geen aanname van de bekende α-waarde om vervolgens onafhankelijkheid te claimen.
8. Gevraagde uitvoer
Lever per onderzoekslijn:
Mathematische afleiding.
Exacte gebruikte RC8-theorems.
Nieuwe kandidaatstellingen.
Benodigde hypotheses.
Dimensionele analyse.
Limietgevallen.
Numerieke schattingen met SST-canonieke constanten.
Target-afhankelijkheidsrisico's.
Concrete falsifiers.
Minimale Lean-proof obligations.
Afhankelijkheden tussen de voorgestelde stellingen.
Rangschik de nieuwe kandidaatstellingen op mathematische haalbaarheid, wetenschappelijke waarde en onafhankelijkheid van bestaande doelwaarden.
Sluit af met een voorgestelde RC9-epic, inclusief stories en acceptance criteria.
9. Restricties
Geen implementatie of wijziging van RC8.
Geen nieuwe ongeautoriseerde axioma's.
Geen automatische theorem-ID-allocatie.
Geen claims van fysische closure zonder bewijs.
Geen overname van gekalibreerde constanten als onafhankelijke voorspellingen.
Behoud EXPLORATORY_NOT_CERTIFIED.
G7–G9 worden als formele certificeringsgates uitgesteld tot v0.4.0, maar inhoudelijke fysische verplichtingen blijven zichtbaar.
Maak steeds onderscheid tussen daadwerkelijk bewezen wiskunde, nieuwe mathematische kandidaten en speculatieve fysische interpretaties.

---

# grok response

**RC9 Electron Closure — Theoretische onderzoekstranche**  
Baseline: **SST-Lean v0.3.1-RC8 (Checkpoint B)** — bevroren, `EXPLORATORY_NOT_CERTIFIED`.  
Geen herhaling van de release-audit. Alleen nieuwe mathematische consequenties van daadwerkelijk bewezen RC8-resultaten.

---

## 1. Beschikbare mathematische fundamenten (RC8)

### T015 — Whole-space Biot–Savart + exacte finite-core heliciteit
**Bewezen (PROOF_DECLARED, CONDITIONAL):**
- `biotSavartVelocity ω x = (1/(4π)) ∫ ω(y) × (x−y)/‖x−y‖³ dy`
- Equivalentie met filament-kernel en Newtonian convolutie `K ⋆ ω`
- A1 absolute Bochner-integrabiliteit (C⁰_c)
- A2 ContDiff + fderiv valt op de bron
- A3 `div u = 0`
- A4 `curl u = ω` voor `div ω = 0`, C¹_c (via zwakke identiteiten + Plummer-regularisatie)
- A5 verval O(‖x‖⁻²), bij `div ω=0` O(‖x‖⁻³); eindige kinetische energie; totale vorticiteit 0
- A6 polaire Stokes → circulatie Γ op elke RC7-normaaldoorsnede
- A7 lineariteit + positieve homothetische schaling
- Exacte heliciteit:  
  `Helicity.total (rubanFiniteCoreTimeIndependentLift velocity) univ t = Γ² (m − 6)`  
  voor native (m=0), angular en equal-arclength (integer m), via `strandTube_total_helicity`, `SelfRealization`, coherent ribbon met linking `m−6`.

### T036 — Ruban finite-core geometrie
Piola-transformatie, circulatie-identiteit `= Γ`, winding, framecovariantie, veldcertificaat (ContDiff, compact support, div-vrij).

### T054 — Intrinsieke torusknooptwist
Algemene native twist-integraal.

### T055 — Vierde-orde expansie
Exacte kwadratische + quartische coëfficiënten + uniforme zesde-orde restterm.

### T056 — Native Gauss linking
`SL_native = −p q` voor coprieme (p,q).  
**Open:** uniforme veilige breedte voor geroteerde ribbons, meridiaan-linking +1, en `SL_m = m − p q`.

### T057 — Conditionele poloidale gear-symmetrie
Rotatie-equivariantie van frame en winding-rooster.

### T058 — Gyromagnetische no-go (harde restrictie)
```lean
proportional_current_moment_g_eq_one :
  j = (Q/M) • p  a.e.  ∧  M>0 ∧ Q≠0 ∧ L≠0
  ∧  magneticCurrentMoment j = (g Q/(2 M)) • L
  →  g = 1
```
Correctiecriterium:
```lean
currentCorrectionMoment_criterion :
  magneticCurrentMoment j = (g Q/(2 M)) • L
  ↔  ∫ x × (j − (Q/M) p) = (Q/M)(g−1) L
```

### T059 — Conditionele geometrische anomalie
Voor T(3,2):  
`a_geom = (|Tw_native|−2)/2 = (5/18)b² − (47/216)b⁴ + O(b⁶)`  
Onder hypothese `b² = (9/5)x` → `x/2 − (141/200)x² + …`  
Discrepantie met QED-benchmark: `−141/200 = −0.705 < −0.328…` (strikt bewezen).

---

## 2. Onderzoekslijn A — Hydrodynamische massa en inertie

### Mathematische afleiding (kandidaat)
RC8 levert `u = biotSavartVelocity ω` met `ω = rubanFiniteCoreOmegaGlobal` (compact support, div-vrij, ContDiff).  
Kinetische energie:
$$
E[u] = \frac12 \int_{\mathbb{R}^3} |u|^2\,dx
$$
is eindig (A5). Dit is **energie-equivalente massa** via $E = Mc^2$-achtige identificatie, maar **niet** inertiële massa.

**Kandidaatstelling A1 (energie-equivalent)**  
Onder de RC8-hypothesen (C¹_c, div-vrij, compact support) bestaat
$$
M_{\text{en}} := \frac{2E[u]}{c^2_{\text{ref}}}
$$
met $c_{\text{ref}}$ een externe referentiesnelheid (niet uit RC8).  
Schaling: $u \propto \Gamma$, dus $E \propto \Gamma^2$, $M_{\text{en}} \propto \Gamma^2$.

**Kandidaatstelling A2 (translationele inertie)**  
Definieer de totale impuls
$$
\mathbf{P} = \rho_0 \int u\,dx
$$
(ρ₀ referentiedichtheid). Voor pure Biot–Savart van compacte, totale-vorticiteit-0 velden is $\mathbf{P}=0$ in het rustframe.  
Een translationele boost $u \mapsto u + \mathbf{V}$ geeft
$$
E(\mathbf{V}) = E_0 + \tfrac12 M_{\text{in}} |\mathbf{V}|^2 + o(|\mathbf{V}|^2)
$$
waarbij $M_{\text{in}}$ de **inertiële massa** is. Dit vereist een dynamische realisatie (lijn D) en is **niet** bewezen in RC8.

**Heliciteit–energie relatie (kandidaat)**  
RC8 geeft $H = \Gamma^2(m-6)$. Voor idealiseerbare Euler-stromen geldt vaak $E \ge C |H|^{3/2}/\|\omega\|_1^{1/2}$ (of analoge ongelijkheden).  
RC8 bewijst geen energie-heliciteit-ongelijkheid; alleen eindigheid van beide.

### Gebruikte RC8-theorems
- `biotSavartVelocity_*` (A1–A7)
- `rubanFiniteCore_total_helicity_*`
- `strandTube_selfRealization`, `spatial_density_bound`

### Hypotheses (nieuw)
- Referentiedichtheid ρ₀ of referentiesnelheid (extern).
- Boost-stabiliteit of travelling-wave-structuur (D).

### Dimensionele analyse
$[E] = \mathrm{L}^5\mathrm{T}^{-2}$ (kinematisch); massa vereist densiteit of $c$.

### Limietgevallen
- Γ → 0 → E → 0, H → 0.
- m = 6 → H = 0 (mogelijke energieminimum-kandidaat).
- Thin-tube limiet (bestaande T015 tendsto-resultaten).

### Numerieke schatting (canon)
Gebruik SST-canonieke Γ, R₀, a* uit RC8 numerieke diagnostiek (Story 10).  
$E$ kan numeriek worden benaderd via de reeds beschikbare CPU-runner (geen nieuwe kalibratie op elektronenmassa).

### Target-afhankelijkheidsrisico
Hoog als $c$ of ρ₀ uit elektronenmassa wordt gehaald. Verboden.

### Falsifiers
- $E=\infty$ onder RC8-hypothesen (weerlegd door A5).
- $M_{\text{in}} \neq 2E/c^2$ bij aantoonbare boost (onderscheid energie vs inertie).

### Minimale Lean-obligations
1. `integrable_sq_biotSavartVelocity` (uit A5).
2. `kineticEnergy_homogeneous_of_degree_two` (schaling in Γ).
3. (Later) `boosted_energy_expansion` — vereist dynamica.

---

## 3. Onderzoekslijn B — Impulsmoment en spin

### Mathematische afleiding
RC8 definieert via T058:
$$
\mathbf{L} = \int x \times p\,d\mu, \qquad p \sim \rho u
$$
Voor het pure vorticiteitsveld is een hydrodynamisch impulsmoment
$$
\mathbf{J}_{\text{hd}} = \rho_0 \int x \times u\,dx
$$
eindig onder A5-verval (O(‖x‖⁻³) bij div-vrij → integraal convergeert).

**Intrinsiek vs extrinsiek**  
Heliciteit $H = \int u\cdot\omega$ is **intrinsiek** (gauge-invariant onder $u\to u+\nabla\phi$ met geschikte verval).  
$\mathbf{J}_{\text{hd}}$ is frame-afhankelijk (extrinsiek t.o.v. oorsprong).

**Kandidaatstelling B1**  
Onder RC8 (compact support, div ω=0, A5): $\mathbf{J}_{\text{hd}}$ is eindig en transformeert als vector onder rotaties (T057-equivariantie kan helpen).

**Kandidaatstelling B2 (winding-afhankelijkheid)**  
Voor de coherente family met winding m:
$$
H = \Gamma^2(m-6)
$$
is exact. Een lineaire relatie $\mathbf{J}_{\text{hd}} \propto (m-6)$ of $\propto m$ is **niet** bewezen; alleen H is exact.

**Spin-1/2 / fermionische statistiek**  
Hydrodynamische heliciteit ≠ quantumspin.  
Benodigde extra structuur:
- 2π- vs 4π-periodiciteit van de fase (of spinor-lift),
- projectieve representatie van SO(3),
- eventueel Madelung-achtige ontbinding (er bestaat al een `MadelungDecomposition.lean`-module, maar geen RC8-claim).

### Gebruikte RC8
- T015 heliciteit-endpoints
- T058 moment-definities
- T057 equivariantie (conditioneel)

### Falsifiers
- Oneindig impulsmoment onder A5-verval.
- Identificatie H ↔ s(s+1)ℏ² zonder extra structuur.

### Lean-obligations
1. `integrable_cross_position_velocity` (uit A5).
2. Rotatiecovariantie van $\mathbf{J}_{\text{hd}}$.
3. Geen automatische spin-identificatie.

---

## 4. Onderzoekslijn C — Magnetisch moment en g-factor

### Harde RC8-restrictie (T058)
Proportionele stroom $j = (Q/M)p$ ⇒ **g = 1** onder de collineaire momentrelatie.

### Kandidaat-doorbraken (niet-proportioneel)
De correctie-identiteit is exact:
$$
\int x\times\bigl(j - \tfrac{Q}{M}p\bigr) = \tfrac{Q}{M}(g-1)L
$$
Elke fysisch gemotiveerde **niet-proportionele** component levert g ≠ 1.

**Mogelijke bronnen (wiskundig te onderzoeken):**
1. **Axiale vs poloïdale stroom** — T057 poloidale symmetrie; interne circulatie langs de torus.
2. **Twist-afhankelijke stroommomenten** — T054/T055 twist-expansie; fasegradiënt ≠ snelheidsveld.
3. **Verschil lading- vs energietransport** — als ladingsdichtheid niet strikt ∝ energiedichtheid.
4. **Elektromagnetische koppeling aan finite-core** — extern; vereist Maxwell + bronnen (niet in RC8).

**Kandidaatstelling C1**  
Zij $j = (Q/M)p + j_{\text{corr}}$ met $j_{\text{corr}}$ ondersteund in de tube en orthogonaal aan p in L²-zin.  
Dan
$$
g-1 = \frac{M}{Q}\frac{\int x\times j_{\text{corr}}}{L}
$$
(precies T058-criterium).

**Geen fit op g≈2.**  
Doel is de **vorm** van $j_{\text{corr}}$ die uit geometrie (twist, winding, poloidale stroom) volgt, niet de numerieke waarde 2.

### Dimensies
$[μ] = \mathrm{stroom}\times\mathrm{oppervlak}$; g dimensieloos.

### Falsifiers
- Elke proportionele realisatie blijft g=1 (T058).
- Correctiestroom die de collineaire relatie schendt zonder integrabiliteit.

### Lean-obligations
1. Constructie van een concrete `j_corr` uit RC8-fase/twist (T054–T057).
2. Integrabiliteit van de correctiemomenten.
3. Geen toekenning van numerieke g-doelwaarden.

---

## 5. Onderzoekslijn D — Dynamische realiseerbaarheid

### Wat RC8 **niet** bewijst
`div u = 0` en `curl u = ω` zijn kinematische identiteiten.  
Zij maken **geen** Euler-oplossing:
$$
\partial_t u + (u\cdot\nabla)u = -\nabla p, \qquad \operatorname{div} u=0.
$$

### Kandidaatstellingen
**D1 (stationaire Euler-compatibiliteit)**  
Voor tijdsonafhankelijk u (RC8 time-independent lift):  
bestaat er een druk p zodanig dat $(u\cdot\nabla)u = -\nabla p$?  
Dit is equivalent met $u\times\omega = \nabla(\cdots)$ (Beltrami of meer algemeen).  
RC8-heliciteit alleen is onvoldoende.

**D2 (travelling-wave / relatief evenwicht)**  
Zoek $u(x-ct)$ of rotatie-evenwichten die de Ruban-geometrie preserven (T057-symmetrie).

**D3 (vorticiteitstransport)**  
$\partial_t\omega + \mathcal{L}_u\omega = 0$. Voor stationair: $\mathcal{L}_u\omega=0$.

**D4 (winding-selectie)**  
Variatie van energie onder heliciteitsconstraint (Arnold-type) of onder vaste linking kan m selecteren.  
RC8 levert de constraint $H=\Gamma^2(m-6)$; de Euler-Lagrange-vergelijking is open.

### Hypotheses
- Extra regulariteit of Beltrami-aanname.
- Of: zwakke oplossingen + dissipatie (buiten huidige scope).

### Falsifiers
- Bewijs dat de RC8-u **geen** druk toelaat (expliciete obstructie).
- Of: constructie van p voor speciale m (bijv. m=6, H=0).

### Lean-obligations
1. Definitie van `eulerPressureCandidate`.
2. `curl (u × ω) = 0` of equivalent als nodige voorwaarde.
3. Geen claim “Euler-oplossing” zonder drukreconstructie.

---

## 6. Onderzoekslijn E — Algemene torusknopen

### Wat RC8 heeft
- T(2,3)-achtige Ruban-geometrie met linking m−6 en H=Γ²(m−6).
- T056: `SL_native = −p q` voor coprieme (p,q).
- **Open (expliciet in registry):** uniforme veilige tubular radius, geroteerde-ribbon scheiding, meridiaan-linking +1, en
  $$
  SL_m = m - pq \qquad\Rightarrow\qquad H \stackrel{?}{=} \Gamma^2(m-pq).
  $$

### Kandidaatstelling E1 (te bewijzen)
Onder coprieme p,q, R₀>0, 0<b<1 en een uniforme ε-reach:
$$
\text{self-linking van de m-geroteerde ribbon} = m - pq.
$$
Dan, via dezelfde SelfRealization-route als Story 9:
$$
H = \Gamma^2(m - pq).
$$
**Dit is geen RC8-resultaat.** T(2,3)-certificaten mogen niet stilzwijgend naar T(3,2) of algemeen (p,q) worden overgedragen.

### Benodigde stappen
1. Uniforme positive width (verbetering van `torusCenterline_eventually_ne_normalPlane`).
2. Meridiaan-linking = +1 voor algemene (p,q).
3. Disjoint winding-homotopie of Gauss-integraal-decompositie.
4. Overdracht van strandTube/SelfRealization-constructie.

### Falsifiers
- Tegenvoorbeeld bij kleine reach of niet-coprieme winding.
- Numeriek: heliciteit ≠ Γ²(m−pq) voor een expliciete T(3,2)- of T(4,3)-configuratie.

### Lean-obligations
- `torusNativeRibbon_rotated_selfLinking_eq` (open).
- Generaliseer `strandRibbon_selfLinking_eq_winding_sub_six` naar `…_sub_pq`.

---

## 7. Onderzoekslijn F — Geometrische alpha en anomalie

### Feiten uit T059
- Geometrische coëfficiënt: −141/200 = −0.705.
- QED-benchmark (vast in proof-spec): ≈ −0.32848.
- Discrepantie is **strikt bewezen** onder de hypothese $b^2=(9/5)x$.

### Onderzoeksvraag
Kunnen **onafhankelijk gemotiveerde** hydrodynamische of geometrische correcties (hogere orde twist, eindige-core effecten, poloidale stromen, energie-heliciteit koppeling) de kloof dichten **zonder** de bekende α als fitdoel te gebruiken?

**Verboden:**
- Retrospectieve parameterfitting.
- Aanname van de experimentele α om vervolgens “onafhankelijkheid” te claimen.

**Toegestaan:**
- Afleiding van een alternatieve amplitude-wet $b(x)$ uit hydrodynamica of variatieprincipes (D).
- Extra termen uit T055-rest of uit niet-proportionele stromen (C).

### Kandidaatstelling F1
Onder een onafhankelijk afgeleide relatie $b=b(x)$ (niet de 9/5-hypothese) geldt
$$
a_{\text{geom}}(b(x)) = \tfrac12 x + c_2 x^2 + O(x^3)
$$
met $c_2$ berekend uit geometrie alleen. Vergelijking met QED is dan een **toets**, geen input.

### Falsifiers
- Elke afleiding die de experimentele α als hypothese invoert.
- Coëfficiënt die alleen klopt na kalibratie op de benchmark.

---

## 8. Rangschikking van kandidaatstellingen

| Rang | Stelling | Haalbaarheid | Wetenschappelijke waarde | Onafhankelijkheid van doelwaarden |
|------|----------|--------------|---------------------------|-----------------------------------|
| 1 | E1: SL_m = m−pq + H=Γ²(m−pq) | Medium (open T056-stappen) | Hoog (generaliseer heliciteit) | Hoog |
| 2 | A1: eindige E[u] + Γ²-schaling | Hoog (grotendeels uit A5) | Medium | Hoog |
| 3 | C1: correctiestroom → g−1 | Hoog (T058 al exact) | Hoog | Hoog (vorm, niet waarde) |
| 4 | B1: eindig hydrodynamisch J | Hoog | Medium | Hoog |
| 5 | D1: drukreconstructie / Beltrami-test | Medium–laag | Zeer hoog | Hoog |
| 6 | A2: inertiële massa via boost | Laag (vereist D) | Hoog | Medium (referentiekaders) |
| 7 | F1: onafhankelijke b(x)-wet | Laag | Hoog | Kritisch (moet onafhankelijk blijven) |
| 8 | Spin-1/2 lift / fermionische structuur | Zeer laag | Hoog | — |

---

## 9. Voorgestelde RC9-epic — Electron Closure (research)

**Doel:** mathematische voorbereiding van electron-closure routes op basis van RC8, zonder fysische closure-claim.

### Stories (voorstel)

| Story | Inhoud | Acceptance criteria |
|-------|--------|---------------------|
| **RC9-S0** | Baseline-binding & obligation ledger | RC8-fingerprint vastgelegd; alle open T056/T058/T059-obligations expliciet; geen nieuwe axiomata |
| **RC9-S1** | Kinetic energy & scaling (A1) | Lean: `kineticEnergy_biotSavart` eindig + homogeneous degree 2 in Γ; numerieke CPU-schatting met RC8-canon (geen m_e) |
| **RC9-S2** | General torus self-linking (E1 kern) | Uniforme width of expliciete reach-hypothese; SL_m = m−pq voor coprieme (p,q) onder die hypothese; meridiaan-linking |
| **RC9-S3** | Heliciteit-generalisatie | Indien S2: H=Γ²(m−pq) via SelfRealization-route; anders: partial met duidelijke gaps |
| **RC9-S4** | Current-correction & g-criterion (C) | Concrete j_corr-kandidaat uit twist/poloidale structuur; integrabiliteit; g−1-formule; **geen** numerieke g-doelwaarde |
| **RC9-S5** | Angular momentum finiteness (B1) | Eindigheid + rotatiecovariantie van J_hd |
| **RC9-S6** | Stationary Euler obstruction/test (D1) | Ofwel drukreconstructie voor speciale m, ofwel expliciete obstructie; documenteer Beltrami-status |
| **RC9-S7** | Anomaly coefficient independence (F) | Alternatieve b(x)-kandidaat of bewijs dat 9/5-hypothese niet hydrodynamisch volgt; discrepantie blijft zichtbaar |
| **RC9-S8** | Research packaging | Nieuwe THEOREM_REGISTRY-kandidaten (geen automatische ID-allocatie); obligation ledger; EXPLORATORY_NOT_CERTIFIED behouden |

### Globale acceptance
- Alle nieuwe statements hebben expliciete hypotheses.
- Geen claim van fysische closure, electron-mass prediction, of g≈2.
- G7–G9 blijven uitgesteld tot v0.4.0; inhoudelijke fysische verplichtingen blijven in het ledger staan.
- Afhankelijkheidsgraph van stellingen is gedocumenteerd (E1 → S3; D1 → A2; C onafhankelijk van F, etc.).

---

### Slotopmerking
RC8 levert een **rigoureuze kinematische en topologische kern** (Biot–Savart, exacte heliciteit Γ²(m−6), g=1-no-go, conditionele anomaliecoëfficiënten).  
RC9 moet daar **nieuwe wiskunde** bovenop zetten: energie, algemene knopen, niet-proportionele stromen, en dynamische obstructies/constructies — steeds met scherp onderscheid tussen bewezen, kandidaat, en interpretatie.

---

## Follow-up checkoffs (2026-12-21)

### RC8 review / package
- [x] RC8 Checkpoint B series package accepted as research packaging (`EXPLORATORY_NOT_CERTIFIED`)
- [x] Stories 7–10 + Story 11 packaging recorded under [`Releases/v0.3.1/RC8/`](../../Releases/v0.3.1/RC8/)
- [ ] G7 independent review
- [ ] G8 Workbench numerical parity (as formal gate)
- [ ] G9 empirical validation
- [ ] GPU / CUDA / Intel Arc / SYCL executed (`NOT_RUN` blijft)

### Proposed RC9 epic stories → delivered under RC9/RC10
- [x] **RC9-S0** Baseline-binding & obligation ledger → RC9 Story00 + RC10 S0 provenance
- [x] **RC9-S1** Kinetic energy & scaling (A1) → RC10 S1 (`KERNEL_VERIFIED` + numerical)
- [x] **RC9-S2** General torus self-linking (E1) → RC10 S2 (**PARTIAL**: odd-q; even-q open)
- [x] **RC9-S3** Heliciteit-generalisatie → RC10 S3 (**PARTIAL**: T(2,3)+odd-q)
- [x] **RC9-S4** Current-correction & g-criterion → RC10 S6 (**PARTIAL**: physical coupling open)
- [x] **RC9-S5** Angular momentum finiteness → RC10 S4 (**PARTIAL**: boost deferred)
- [x] **RC9-S6** Stationary Euler obstruction/test → RC10 S5 (**PARTIAL**)
- [x] **RC9-S7** Anomaly coefficient independence → RC10 S8 (independence **UNRESOLVED**)
- [x] **RC9-S8** Research packaging → RC9 Stories 00–20 contracts + RC10 S9 evidence pack

Authoritative closed plans: [✅epic_rc9_electron_closure](✅done/✅epic_rc9_electron_closure/✅epic.plan.md), [✅epic_rc10_electron_closure_proof](✅done/✅epic_rc10_electron_closure_proof/✅epic.plan.md). Original RC8 PLAN_ONLY sketch (now checked off): [✅epic_rc8_biot-savart_helicity_dc295d02.plan.md](✅done/✅epic_rc8_biot-savart_helicity_dc295d02.plan.md).

---
Powered by [AI Exporter](https://saveai.net)