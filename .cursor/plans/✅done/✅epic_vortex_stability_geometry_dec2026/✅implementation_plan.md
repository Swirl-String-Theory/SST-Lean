# Implementatieplan · Vier december-2026 vortex-preprints in `SST-Lean`

## Doel en bronverankering

Dit plan werkt de vier aangeleverde december-2026 preprints en hun bijbehorende SST-toetsen uit tot een vier-story epic **uitsluitend binnen `SST-Lean`** (in lijn met het eerdere voltooide [`✅epic_euler_vortex_literature`](file:///c:/workspace/projects/SST-Lean/.cursor/plans/%E2%9C%85done/%E2%9C%85epic_euler_vortex_literature/%E2%9C%85epic.plan.md)), met `SST-Workbench` (`A047 v0.5.4`, `A075 v0.2.11–v0.2.15.2`, `A085 v0.2.1`, `A031 v0.2.0`, `A003 v0.1.1`) en `SwirlStringTheory/SST-CANON` (`v0.8.36`) strikt **read-only** als referentiebron.

De uitvoering start verplicht met **Story 1 (Lee)** om de Kelvin-mode-identificatie (eigenwaarderesidu, rooster-/domein-invariantie en schaalwetscheiding) te kwalificeren **vóór** een nieuwe Ruban-Floquet-sweep.

### Gepinde bronnen

| # | Preprint | Gepinde PDF SHA-256 | Read-only referentie in Workbench / Canon |
|---|---|---|---|
| 1 | **Lee** — *Existence and degenerate-perturbation bifurcation of viscous critical-layer eigenmodes in swirling vortices* ([arXiv:2612.33115v1](https://arxiv.org/abs/2612.33115), 20 dec 2026) | `8cd13e850c35349b3007a1052dc3b6ff74f54788fc0df008446d0049543bbc88` | `A047 v0.5.4` (`sst_cc/memory_euler.py`, `sst_bkm/spectral.py`, `FALSIFIER_SPEC.md`); `A075 v0.2.11–v0.2.15.2`; `A085 v0.2.1` |
| 2 | **Uyar** — *A linear upper bound for ropelength: Packing spherical diagrams by folding the boundaries of disks* ([aliuyar.dev](https://www.aliuyar.dev/math/diao-linear-ropelength/), 20 dec 2026) | `2606dccc60214cff7fa8c6260e88abc906ac6a986291a84625c537870c201951` | `Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz`; `A003-v0.1.1/xyz/torus_5_1_*.xyz`; Canon `app:resolved_tube_contact_stress_geometry` |
| 3 | **Araya Day & Beenakker** — *Random-matrix theory of vortex stability in a chaotic Bose–Einstein condensate* ([arXiv:2612.36945v1](https://arxiv.org/abs/2612.36945), 22 dec 2026) | `48dc5ec579c8f4ea53cdcdb53604bd14bef5ad4cd3d81b9d87b07b13924c3fe5` | Canon `subsec:rt_kam_floquet_normal_form` (ll. 5150–5235, 5460–5555); `A031 v0.2.0`; `Verification/EulerImpulseReduction.lean` |
| 4 | **Yang** — *Finite-Time Blow-Up with Bounded Vorticity for the Three-Dimensional Incompressible Euler Equations* ([arXiv:2612.32830v1](https://arxiv.org/abs/2612.32830), 20 dec 2026) | `07915cdead9308af9254098e2cad234d35c405bd0650007f8a6d4ec83cc5d038` | `A047 v0.5.4` (`sst_cc/memory_euler.py`, `sst_bkm/resolution.py`, `ACCEPTANCE_CRITERIA.json`); `SST/FiniteCore/VortexStability.lean` (`T065`) |

### Gecontroleerde `SST-Lean`-baseline

- `HEAD`: `56e1d438` (*Add ElectronClosure theorem families T075 through T077*), met bestaande niet-gecommitte werkboomwijzigingen voor `T078–T080` (`ROADMAP.md`, `SST.lean`, `THEOREM_REGISTRY.json`, `VALIDATION.md`, `Verification/BoundarySmoke.lean`, plus `SST/ElectronClosure/{ElectronMagneticMoment,JointElectronClosure,FalsifiablePredictions}.lean`).
- Toolchain & Python: `leanprover/lean4:v4.34.0-rc2`, Python `3.13.9`, NumPy `2.5.3`, SciPy `1.17.1`.
- Bestaande relevante modules:
  - [`SST/FiniteCore/RubanReach.lean`](file:///c:/workspace/projects/SST-Lean/SST/FiniteCore/RubanReach.lean) & [`SST/FiniteCore/RubanTubularCertificate.lean`](file:///c:/workspace/projects/SST-Lean/SST/FiniteCore/RubanTubularCertificate.lean) — globale Federer-reach (`0.140385 R0`) en diffeomorfisme voor `T(2,3)`.
  - [`Verification/TorusTubularCertificates.lean`](file:///c:/workspace/projects/SST-Lean/Verification/TorusTubularCertificates.lean) — `J > 0` voor `T(2,5)` tot `a = 1/20` en globale injectiviteit `T25_tubularMap_injective` voor `a = 1/40` (Federer metric reach `HasReachAtLeast` voor `T(2,5)` is nog open).
  - [`Verification/QuantitativeTorusGeometry.lean`](file:///c:/workspace/projects/SST-Lean/Verification/QuantitativeTorusGeometry.lean) — blauwdruk voor `HasReachAtLeast` + constructieve veilige lintbreedte op `T(3,2)`.
  - [`Verification/EulerImpulseReduction.lean`](file:///c:/workspace/projects/SST-Lean/Verification/EulerImpulseReduction.lean) — KKS-symplectische reductie (`kksQuotientForm_skew`, `kksQuotientForm_nondegenerate`, `kksForm_closed_cartan`).
  - [`SST/FiniteCore/VortexStability.lean`](file:///c:/workspace/projects/SST-Lean/SST/FiniteCore/VortexStability.lean) — `T065` relatieve-energiestabiliteit (`relativeEnergy_derivative_bound`, `relativeEnergy_le_exp`).
  - [`Verification/DraftTubeBenchmark.lean`](file:///c:/workspace/projects/SST-Lean/Verification/DraftTubeBenchmark.lean) — blauwdruk voor exacte rationele benchmark-verificatie en interval-enclosure-gates in `Verification/`.

```mermaid
flowchart LR
    S1["Story 1 · Lee (EERSTE STAP)<br/>Viskeuze q-vortex benchmark<br/>(radiaal + 3D FFT) & pre-Floquet gate"]
    S2["Story 2 · Uyar<br/>Afzonderlijke normaalbuis-certificaten<br/>T(2,3) trefoil & T(2,5) cinquefoil"]
    S3["Story 3 · Araya Day & Beenakker<br/>Hamiltoniaanse Krein-signatuur &<br/>Floquet-multiplier tracker"]
    S4["Story 4 · Yang<br/>Volumetrische max-rek resolutiegate &<br/>T065 symmetrische-rek verscherping"]

    S1 -- "verplichte Kelvin-identificatiegate<br/>vóór elke Ruban-Floquet-sweep" --> S3
    S2 -- "geometrische tube-toelating<br/>(seed + kernradius a)" --> S3
    S2 -- "seed-validatie (σ=0.05 vs σ=0.42)" --> S4
```

---

## User Review Required

> [!IMPORTANT]
> **Bescherming van lopende `T078–T080`-werkboom & geen nieuwe `SST_T…`-ID's:**
> Alle nieuwe Lean-modules landen uitsluitend onder `Verification/` (niet geïmporteerd door `SST.lean`), zonder `THEOREM_REGISTRY.json`, `SST.lean` of de bestaande niet-gecommitte `T078–T080`-bestanden te wijzigen. Elke Lean-module wordt rechtstreeks gecontroleerd met `lake env lean -DwarningAsError=true` en `#print axioms` (uitsluitend de drie toegestane axioma's `propext`, `Classical.choice`, `Quot.sound`), gevolgd door volledige online certificering `python -B Verification/certify.py`.

> [!WARNING]
> **Strikte epistemische niet-overdrachtsregels (formeel vastgelegd in elke story):**
> 1. **Lee:** Viskeuze schaalwetten ($\mathrm{Re}^{-1}$ voor Kelvin-golven, $|\Phi'_c|^{2/3}\mathrm{Re}^{-1/3}$ voor kritische-laagmodes, $\mathrm{Re}^{-1/4}$ voor pseudomodes) worden **niet** overgenomen als voorspelling voor de inviscide Ruban-knoop ($\nu = 0$).
> 2. **Uyar:** De formele Lean 4.37.0-build van Uyar is **niet** onafhankelijk herhaald. De algemene existentiebovengrens $\mathrm{Rop}(K) \le C\,\mathrm{cr}(K)$ certificeert **geen** specifieke Ruban-seed, energieminimum of twistsector.
> 3. **Araya Day & Beenakker:** Het fononkanaal van een Bose–Einstein-condensaat, Wigner–Dyson-statistiek (GOE/GUE) en $P_{\mathrm{unstable}} = \operatorname{erf}(\xi)$ zijn **niet** overdraagbaar naar incompressibele 3D Euler-dynamica. Krein-signatuuranalyse vereist vooraf aangetoonde Hamiltoniaanse/symplectische structuur.
> 4. **Yang:** Niet-convergentie van maximale rek $\|(\nabla u + \nabla u^\top)/2\|_\infty$ onder roosterverfijning houdt kernstabiliteit strikt **onbeslist** (`UNDECIDED`); het is een resolutiecontrole, **geen** bewijs voor een eindige-tijdssingulariteit in de Ruban-trefoil.

> [!NOTE]
> **G6-snelheidsbudget & offline reproduceerbaarheid:**
> `Verification/certify.py` draait automatisch `python -B -m unittest discover -s Verification -p test_*.py`. Alle nieuwe `Verification/test_*.py`-bestanden draaien daarom snelle (< 10 s), volledig hermetische controles zonder verplichte afhankelijkheid van bestanden buiten `SST-Lean`. De zwaardere benchmarks (hogere radiale $M$, 4-decades $\mathrm{Re}$-sweep, 3D-FFT-boxladder en optionele scan op `SST-Workbench/02_libraries/A003-v0.1.1` `5_1`-seeds) draaien via expliciete CLI-commando's op de runner-scripts en schrijven hun JSON-bewijs naar `Integration/`.

> [!IMPORTANT]
> **Epic/Story Hard-Gate uitvoeringsdiscipline (na goedkeuring):**
> Zodra je dit plan goedkeurt, maak ik de epic-map `.cursor/plans/epic_vortex_stability_geometry_dec2026/` aan met `epic.plan.md` en vier losse story-bestanden, en voer ik **één story per keer** uit in volgorde `Story 1 → Story 2 → Story 3 → Story 4` met volledige verificatie, checkbox/frontmatter-updates en `✅`-hernoeming per afgeronde story. Git-commits worden alleen aangemaakt wanneer je daar expliciet om vraagt.

---

## Proposed Changes

### Epic-planstructuur (aangemaakt na goedkeuring)

#### [NEW] `.cursor/plans/epic_vortex_stability_geometry_dec2026/epic.plan.md`
Overzicht, gepinde bron-SHA-256's, terugkoppelingstabel naar `SST_T001–T081`, story-index en verificatie-trace.

#### [NEW] `.cursor/plans/epic_vortex_stability_geometry_dec2026/story01_lee_viscous_q_vortex.plan.md`
#### [NEW] `.cursor/plans/epic_vortex_stability_geometry_dec2026/story02_uyar_normal_tube_certificates.plan.md`
#### [NEW] `.cursor/plans/epic_vortex_stability_geometry_dec2026/story03_araya_day_beenakker_krein_floquet.plan.md`
#### [NEW] `.cursor/plans/epic_vortex_stability_geometry_dec2026/story04_yang_volumetric_strain_gate.plan.md`

---

### Story 1 (EERSTE STAP) · Lee — Viskeuze $q$-vortex benchmark & pre-Floquet Kelvin-mode-gate

**Doel:** Toets de Kelvin-mode-identificatie in twee lagen (radiaal onbegrensd op Lee verg. 2.9 + 3D-periodieke A047-compatibele gelineariseerde NS-grid) en formaliseer de wiskundige basis + pre-Floquet toelatingsgate in Lean, **vóór** een nieuwe Ruban-Floquet-sweep.

#### [NEW] [LeeSwirlingVortexContract.md](file:///c:/workspace/projects/SST-Lean/Verification/LeeSwirlingVortexContract.md)
Formeel benchmarkcontract (parallel aan `DraftTubeBenchmarkContract.md`):
- Pint PDF SHA-256 `8cd13e850c35349b3007a1052dc3b6ff74f54788fc0df008446d0049543bbc88`, basisprofielen van de $q$-vortex (verg. 2.1–2.2):
  $$\Omega(r) = \frac{1 - e^{-r^2}}{r^2}, \qquad \bar{U}_z(r) = \frac{1}{q}e^{-r^2}, \qquad \bar{\omega}_z(r) = 2e^{-r^2}, \qquad \omega_c(r) = m\Omega(r) + \kappa \bar{U}_z(r)$$
  voor de twee referentieconfiguraties: **Lamb–Oseen** $(m, \kappa, q) = (1, 1.0, \infty)$ en **Batchelor** $(m, \kappa, q) = (2, 3.0, 4.0)$.
- Pint exacte referentiewaarden uit Tabellen 1–5 (discrete Kelvin-golven $\sigma^{(0)}_d$, eerste-orde $\sigma^{(1)}_d$, $\mathrm{Re} = 10^4$ eigenwaarden $-0.00400044 - 1.20982938i$ en $-0.01232488 - 3.14131447i$, kritische-laagtakken $\sigma^\nu_{c,\pm}$ bij $r_c \approx 1.49$ over $\mathrm{Re} \in \{10^3, 10^4, 10^5, 10^6\}$, $|\Phi'_c|^{2/3}$ vs $k_{\mathrm{eff}}^2$-ratio's, en $\sigma_{\min} \sim 10^{-16}$ in $\sigma^\nu_p$).
- Legt vooraf de **pre-Floquet Kelvin-identificatiegate** vast:
  1. Eigenwaarderesidu $\|(\mathcal{L}^\nu_{m\kappa} - \sigma I)v\|_E / \|v\|_E \le 10^{-10}$ (radiaal) en $\le 10^{-8}$ (3D Arnoldi).
  2. Radiale/roosterverfijning bij vast $\mathrm{Re}$: verschuiving $|\Delta \sigma|$ monotoon dalend en $\le 10^{-7}$ tussen de fijnste twee niveaus.
  3. Map-schaal / domeingrootte-scan ($L$-variatie en $R_{\max}$- / $L_\perp$-variatie): discrete Kelvin-tak mag niet verschuiven boven tolerantie ($\le 10^{-8}$ radiaal op onbegrensd domein; gecontroleerde exponentiële vervalband in eindige 3D-box $L_\perp$). Een vermeende Kelvin-tak die met rooster of domeingrootte verschuift krijgt status `REJECTED_DOMAIN_OR_GRID_SHIFT`.
  4. $\mathrm{Re}$-schaalwet-discriminatie: discrete Kelvin-demping past $\propto \mathrm{Re}^{-1}$ met kwadratische restterm $O(\mathrm{Re}^{-2})$; kritische-laagtakken vertonen $|\operatorname{Re}\sigma^\nu_{c,\pm}| \propto |\Phi'_c|^{2/3}\mathrm{Re}^{-1/3}$ met twee gesplitste takken; pseudomodes in $\sigma^\nu_p$ vertonen kleine resolventnorm $\sigma_{\min}$ zonder rooster-/map-invariantie.
  5. Expliciete niet-overdrachtsclausule: geen toepassing van $\mathrm{Re}^{-1}$ of $\mathrm{Re}^{-1/3}$ als voorspelling voor inviscide Ruban-knopen.

#### [NEW] [LeeSwirlingVortexBenchmark.lean](file:///c:/workspace/projects/SST-Lean/Verification/LeeSwirlingVortexBenchmark.lean)
Kernel-geverifieerde Lean 4-module (zonder `sorry`, alleen `propext, Classical.choice, Quot.sound`):
- **Analytische basisstellingen van Lee §§2–5:**
  - `qVortexOmega`, `qVortexAxialVel`, `qVortexAxialVorticity`, `advectionFreq` met bewijzen `qVortexOmega_pos`, `qVortexAxialVorticity_pos`, en de exacte identiteit $\bar\omega_z(r) = 2\Omega(r) + r\Omega'(r)$ voor $r > 0$.
  - **Reynolds–Orr halfvlak-uitsluiting (Stelling 3.1(i)):** `reynoldsOrr_excludes_eigenvalue` — gegeven $E > 0$ en de energiebalans $\operatorname{Re}(\sigma) E \le (M_{\mathrm{strain}} - \kappa^2/\mathrm{Re}) E$, bestaat er geen eindige-energie-eigenwaarde met $\operatorname{Re}(\sigma) > M_{\mathrm{strain}} - \kappa^2/\mathrm{Re}$.
  - **$2 \times 2$ gedegenereerde seculaire bifurcatie (Stelling 5.2):** exacte karakteristieke vergelijking voor $\widehat W \in \mathbb{C}^{2\times 2}$, discriminant $\Delta_{\mathrm{sec}} = (\widehat W_{11}-\widehat W_{22})^2 + 4\widehat W_{12}\widehat W_{21}$, wortels $\Lambda_\pm = \frac12(\operatorname{tr}\widehat W \pm \sqrt{\Delta_{\mathrm{sec}}})$ en splitsingsidentiteit $\Lambda_+ - \Lambda_- = \sqrt{\Delta_{\mathrm{sec}}}$, plus `symmetric_diagonal_zero_coupling_no_split` (bewijst dat radiale asymmetrie of niet-nul koppeling nodig is voor splitsing).
  - **Asymptotische schaalwetscheiding:** voor elke $\mathrm{Re} > 1$ geldt $\mathrm{Re}^{-1} < \mathrm{Re}^{-1/3} < \mathrm{Re}^{-1/4}$ en de exacte kritische-laagbalans $\delta = (|\Phi'_c|\mathrm{Re})^{-1/3} \implies (\mathrm{Re}\,\delta^2)^{-1} = |\Phi'_c|\delta = |\Phi'_c|^{2/3}\mathrm{Re}^{-1/3}$.
- **Exacte rationele verificatie van Tabellen 1–5:**
  - Gecontroleerde verhoudingen: Batchelor/Lamb–Oseen $|\Phi'_c|^{2/3}$-ratio (`1.0189 / 0.5379 ≈ 1.894`) vs gemeten dempingsratio (`0.16359 / 0.08912 ≈ 1.836`, verschil $< 3.5\%$) tegenover $k_{\mathrm{eff}}^2$-ratio (`10.8006 / 1.4527 > 7.4`).
  - Ongeregulariseerde $2\times 2$-projectie overschat demping met factor $> 20$ bij $\mathrm{Re} = 10^4$ (`5.383 / 0.2126 > 25`, `8.253 / 0.3978 > 20`).
  - Kelvin $O(\mathrm{Re}^{-2})$-resttermratio's uit Tabel 5 (`4.14e-8 / 4.14e-12 = 10^4`).
- **Formele pre-Floquet mode-identificatiegate (`ModeIdentificationVerdict`):**
  - `inductive ModeClass | discreteKelvin | viscousCriticalLayer | pseudomodeOrUnresolved | rejectedGridOrDomainShift`
  - Enclosure-soundness-stellingen (`kelvinGate_rejects_domain_shift`, `kelvinGate_passes_only_if_invariant_and_low_residual`) en een expliciet niet-overdrachtspredikaat `ViscousScalingPredictsInviscidRuban : Prop := False`.

#### [NEW] [lee_q_vortex_benchmark.py](file:///c:/workspace/projects/SST-Lean/Verification/lee_q_vortex_benchmark.py)
Uitvoerbare FP64 Python/SciPy-benchmark in **twee lagen** (beide vereist door A2):
- **Laag 1 — Radiale spectrale collocatie op Lee verg. (2.5)–(2.9):**
  - **Primaire onbegrensde discretisatie (mapped associated Legendre / algebraïsche map $r(\zeta) = L\sqrt{(1+\zeta)/(1-\zeta)}$ in toroïdale–poloïdale vorm $(\tilde\psi, \tilde\chi)$):**
    - Exacte poolregulariteit $r^{|m|}$ bij $r = 0$ en solenoïdale uitdoving $r \to \infty$ zonder buitenwand, opleverend de standaard $2M \times 2M$-eigenwaardematrix $(\mathcal{L}^\nu_{m\kappa} - \sigma I)\tilde\wp = 0$ met exacte energie-norm $E(\tilde{\mathbf u})$.
  - **Onafhankelijke eindige-domein controlediscretisatie (Chebyshev-collocatie op $[0, R_{\max}]$ met snelheid-druk-formulering verg. 2.5a–d):**
    - Maakt directe $R_{\max}$-domeingrootte-variatie mogelijk naast de $L$-variatie op het onbegrensde domein!
  - **Benchmarkprotocol:**
    1. Radiale verfijning bij vast $\mathrm{Re} = 10^4$ (standaard $M \in \{60, 90, 120\}$ voor snelle verificatie; CLI `--full` tot $M \in \{200, 300, 400\}$).
    2. Map-schaalscan $L \in [L_0 - 0.2, L_0 + 0.2]$ (bijv. Lamb–Oseen $L_0 = 8.5$ en $3.5$; Batchelor $L_0 = 5.0$ en $2.5$) + $R_{\max}$-scan ($R_{\max} \in \{8, 12, 16\}$): kwantificeert exacte stabiliteit van discrete Kelvin-golven versus continue verplaatsing langs $\sigma^\nu_{c,\pm}$ en grillige verstrooiing in $\sigma^\nu_p$.
    3. $\mathrm{Re}$-sweep over $\mathrm{Re} \in \{10^3, 10^4, 10^5, 10^6\}$ voor zowel Lamb–Oseen `(1, 1.0, ∞)` als Batchelor `(2, 3.0, 4.0)`: meet eigenwaarderesidu $\|(\mathcal{L}^\nu - \sigma I)v\|_E / \|v\|_E$, pseudospectrale kleinste singuliere waarde $\sigma_{\min}(\mathcal{L}^\nu - \sigma I)$, log–log-helling en $O(\mathrm{Re}^{-2})$-restterm van discrete Kelvin-takken, en log–log-helling + taksplitsing $\Delta\sigma_r$ van kritische-laagtakken.
- **Laag 2 — 3D-periodieke A047-compatibele viskeuze gelineariseerde NS-test:**
  - Hergebruikt het exacte Fourier-projectie- en strikte $2/3$-dealiasingschema van A047 (`Field` uit `memory_euler.py`: $\mathbf{k}$-rooster, Leray-projector $\mathcal{P}$, strikte $|m_i| < N/3$-masker, maar nu als matrix-vrije **gelineariseerde viskeuze NS-operator** $\mathcal{L}_{\mathrm{3D}} u' = \mathcal{P}\big(\bar{\mathbf U}\times(\nabla\times u') + u'\times\bar{\boldsymbol\omega}\big) + \mathrm{Re}^{-1}\Delta u'$).
  - Zet een rechte Lamb–Oseen / Batchelor-wervelkolom langs $z$ met axiale lengte $L_z = 2\pi/\kappa$ en periodieke transversale box $L_\perp \in \{8, 12, 16\}$ (met $N_\perp \in \{32, 48, 64\}$, $N_z = 8$ voor de exacte $\kappa$-harmonische via 2D-slice + $i\kappa$, geverifieerd tegen een volledige 3D-FFT-evaluatie op $N_\perp \times N_\perp \times N_z$!).
  - Gebruikt shift-invert / Arnoldi (`scipy.sparse.linalg.eigs`) rond Lee's discrete Kelvin-eigenwaarde $\sigma^\nu_d$ én rond een punt in $\sigma^\nu_p$, en meet direct:
    - Residu $\|\mathcal{L}_{\mathrm{3D}} v - \sigma v\|_2 / \|v\|_2$ en divergentie $\|\nabla\cdot v\|_\infty$;
    - Verschuiving $|\sigma(N_{\perp,2}) - \sigma(N_{\perp,1})|$ onder roosterverfijning;
    - Verschuiving $|\sigma(L_{\perp,2}) - \sigma(L_{\perp,1})|$ onder transversale boxvergroting (aantonend dat periodieke beeldwervels op te kleine box $L_\perp = 6$ de modus verschuiven en de gate terecht `REJECTED_DOMAIN_SHIFT` triggert totdat $L_\perp$ voldoende groot is!).
- Schrijft het volledige bewijsrapport naar `Integration/LeeQ_Vortex_Benchmark_Evidence.json` met expliciet eindoordeel `pre_floquet_kelvin_gate`.

#### [NEW] [test_lee_q_vortex_benchmark.py](file:///c:/workspace/projects/SST-Lean/Verification/test_lee_q_vortex_benchmark.py)
Snelle G6-regressietests (uitgevoerd door `certify.py`):
- Verifieert $q$-vortex basisprofielen, energienorm en Reynolds–Orr ongelijkheid.
- Verifieert op een compacte radiale run dat de eerste countergrade/cograde Lamb–Oseen Kelvin-modus binnen referentietolerantie ligt, $L$-invariant is, $\mathrm{Re}^{-1}$-demping volgt en `PASS` krijgt, terwijl een $\sigma^\nu_p$-pseudomodus / kunstmatig verschuivende tak door de gate wordt verworpen.
- Verifieert de 3D-A047-FFT-linearisatie (gelijkheid van 3D-FFT en $(k_x, k_y, \kappa)$-slice, divergentievrijheid, en domeinverschuivingsdetectie op te kleine $L_\perp$).

---

### Story 2 · Uyar — Afzonderlijke normaalbuis-injectiviteitscertificaten voor Ruban-trefoil en -cinquefoil

**Doel:** Lever afzonderlijke, verifieerbare geometrische certificaten voor de Ruban-trefoil `T(2,3)` en Ruban-cinquefoil `T(2,5)` (lokaal én ver uit elkaar gelegen boogsegmenten), met harde afwijzing bij overlap en expliciete afbakening ten opzichte van Uyar's algemene existentiebovengrens.

#### [NEW] [UyarRopelengthContract.md](file:///c:/workspace/projects/SST-Lean/Verification/UyarRopelengthContract.md)
- Pint PDF SHA-256 `2606dccc60214cff7fa8c6260e88abc906ac6a986291a84625c537870c201951` en legt vast dat Uyar's Lean 4.37.0-bewijs **niet** onafhankelijk in deze repo is herhaald (`UYAR_REBUILD = NOT_RUN`).
- Definieert de exacte normaalbuis-injectiviteitseis (Uyar §1 & Lemma 6.1, radiusconventie $\tau(\gamma)$): de afbeelding $(s, u, v) \mapsto \gamma(s) + u N(s) + v B(s)$ op $S^1 \times D_a$ moet injectief zijn, met afzonderlijke rapportage van:
  1. **Lokale obstructie:** krommingsgrens $\kappa_{\max} a < 1$ en lokale Jacobiaan-ondergrens $J_{\min}(a) > 0$.
  2. **Niet-lokale obstructie (verre boogsegmenten):** dubbel-kritische zelfafstand $\tfrac12 d_{\mathrm{dcsd}}(\gamma) > a$ en directe overlapzoektocht op paren $(s_1, s_2)$ buiten de lokale krommingsband.
- Definieert de verwerpingsregel (`REJECTED_OVERLAP` zodra een expliciet overlappend puntenpaar $(s_1, u_1, v_1) \ne (s_2, u_2, v_2)$ met $\|(u_i, v_i)\| < a$ wordt aangetoond) en de non-promotieregel (Uyar's $\mathrm{Rop}(K) \le C\,\mathrm{cr}(K)$ certificeert geen enkele Ruban-seed, energieminimum of twistsector).

#### [NEW] [RubanCinquefoilTubularCertificate.lean](file:///c:/workspace/projects/SST-Lean/Verification/RubanCinquefoilTubularCertificate.lean)
Kernel-geverifieerde Lean 4-module (zonder `sorry`, alleen de 3 standaardaxioma's):
- **Nieuwe globale Federer metric reach voor `T(2,5)` cinquefoil** (`R0 = 1`, `b = 77/500`), naar het bewezen model van `QuantitativeTorusGeometry.lean` (`T(3,2)`) en `RubanReach.lean` (`T(2,3)`):
  - Bewijst exacte verre-koorde ondergrens `T25_far_chord_ge` en nabije-koorde kwadratische ondergrens `T25_near_chord_sq_ge` + double-MVT normale versnellingsgrens.
  - Bewijst `T25_reach_ge_certifiedRadius : HasReachAtLeast (torusCenterlineImage 2 5 1 (77/500)) T25_reachRadius` met expliciete rationele straal `T25_reachRadius` (streefwaarde `1/20 = 0.05` of de scherpste haalbare rationele ondergrens boven `1/20` — een directe aanscherping t.o.v. de bestaande `1/40` in `T25_tubularMap_injective`!).
  - Bewijst `T25_tubularMap_injective_certified` op `[0, 2π) × openDisk T25_reachRadius` en constructieve veilige lintbreedte voor `T(2,5)`.
- **Afzonderlijke certificaat-records voor trefoil en cinquefoil:**
  - `RubanSeedTubeCertificate (p q : ℕ) (R0 b a : ℝ)` die lokaal (`det_pos` / `J > 0`), niet-lokaal (verre koorden $\ge 2a$), globale injectiviteit (`injective_period`) en Federer metric reach (`reach_ge`) afzonderlijk vastlegt, met twee concrete instanties:
    - `rubanTrefoilT23Certificate` (hergebruikt `SST.FiniteCore.rubanEmbeddedTubularCertificate` en `rubanReach_ge_certifiedRadius`, `a < 0.140385`);
    - `rubanCinquefoilT25Certificate` (gebouwd op de nieuwe `T25_reach_ge_certifiedRadius` en `cert_T25`).
- **Overlap-verwerpingsstelling & concrete negatieve getuigen:**
  - `normalTube_overlap_rejects_embedding`: elk expliciet paar $(t_1, u_1, v_1) \ne (t_2, u_2, v_2)$ met $\|(u_i, v_i)\| < a$ en $\Phi(t_1, u_1, v_1) = \Phi(t_2, u_2, v_2)$ impliceert $\neg \text{InjectiveOn}$.
  - Concrete kernel-bewijzen `T23_sigma_0p42_rejected_overlap` en `T25_sigma_0p42_rejected_overlap`: op $t_1 = 0, t_2 = \pi$ hebben beide knopen $\|(C(\pi) - C(0))\| = 2b = 0.308 < 2 \times 0.42 = 0.84$, en het middelpunt $\frac12(C(0) + C(\pi)) = (1, 0, 0)$ ligt exact in de open normaalschijf van straal $a = 21/50 = 0.42$ bij zowel $t_1 = 0$ als $t_2 = \pi$ (aangezien $C(0) = (1+b, 0, 0)$ met $N(0) = (1, 0, 0)$ en $C(\pi) = (1-b, 0, 0)$ met $N(\pi) = (-1, 0, 0)$, geeft $u_1 = -b, u_2 = -b, v_1 = v_2 = 0$ exact $\Phi(0, -b, 0) = (1, 0, 0) = \Phi(\pi, -b, 0)$ met $|-b| = 0.154 < 0.42$!!).
  - Merk op: dit bewijst zelfs sterker een **exacte analytische bovengrens op de reach** van zowel `T(2,3)` als `T(2,5)`: voor elke $a > b = 77/500 = 0.154$ overlapt de normaalbuis exact in $(1, 0, 0)$ (`torus_two_odd_overlap_above_b` — een vlijmscherpe stelling die meteen laat zien dat `T(2,3)` met $0.140385$ al binnen $9\%$ van het exacte theoretische plafond $0.154$ zit!).
- **Uyar non-promotiestelling:** `uyarLinearBound_does_not_certify_seed_or_energy_or_twist` — formeel tegenbewijs (expliciet model met geldige lineaire ropelength-bovengrens waarin een concrete seed toch overlapt, geen energieminimum is en de twistsector onbepaald blijft).

#### [NEW] [ruban_tube_injectivity_certifier.py](file:///c:/workspace/projects/SST-Lean/Verification/ruban_tube_injectivity_certifier.py)
Zelfstandige Python normaalbuis-certificeerder voor discrete en analytische seeds:
- **Gecontroleerde seed-inventaris (twee strikt gescheiden families):**
  - *Ruban-trefoil `T(2,3)`*:
    1. Gepinde fixture [`Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz`](file:///c:/workspace/projects/SST-Lean/Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz) (SHA-256 geverifieerd) bij $a \in \{0.017437\ (\xi), 0.05\ (\delta / \sigma_{\text{thin}}), 0.140385\ (\text{Lean reach}), 0.16\ (>b), 0.42\ (\text{A047 baseline }\sigma)\}$.
    2. Analytische equal-arclength `T(2,3)` seeds ($N = 2048, 4096$).
  - *Ruban-cinquefoil `T(2,5)` (en optioneel `T(5,2)` + read-only `A003-v0.1.1` `torus_5_1_*.xyz` indien aanwezig)*:
    1. Deterministische equal-arclength `T(2,5)` seeds ($b = 0.154$, $N = 2048, 4096$) bij $a \in \{0.025, 0.05, 0.10, 0.16, 0.42\}$.
    2. Optionele read-only audit van `SST-Workbench/02_libraries/A_knot_libraries/A003_Fourier_Knot_Seed_Atlas/A003-v0.1.1/xyz/torus_5_1_direct_uniform_s_polyline_N2400.xyz` (met SHA-256-pin) wanneer het pad aanwezig is.
- **Twee gescheiden geometrische controles per (seed, kernradius $a$):**
  1. **Lokaal:** discrete kromming $\kappa_i$ (circumradius op drie opeenvolgende punten), lokale krommingsstraal $r_{\text{loc}} = 1/\kappa_{\max}$, normale Jacobiaan $J_{\min}(a) = \min_i (1 - a \kappa_i)$, en directe controle op kruisende naburige normaalvlakken.
  2. **Niet-lokaal (verre boogsegmenten):** berekening van de volledige afstandsmatrix buiten de lokale boogband $d_{\text{arc}} \ge s_{\text{loc}}$, schatting van dubbel-kritische zelfafstand $\tfrac12 d_{\mathrm{dcsd}}$ (met conservatieve polygoon-koordcorrectie $-h_{\max}/2$ per segment), én een directe **normaalschijf-overlapzoeker** die voor elk kandidaat-nabij paar $(i, j)$ de exacte snijlijn van de twee normaalvlakken en het minimum-norm snijpunt $P_* = C_i + u_i N_i + v_i B_i = C_j + u_j N_j + v_j B_j$ oplost (via 2D-projectie/lineair systeem). Als $\max(\|(u_i, v_i)\|, \|(u_j, v_j)\|) < a$, dan wordt die seed hard **verworpen** (`REJECTED_OVERLAP`) met opslag van de exacte getuige $(i, j, u_i, v_i, u_j, v_j, P_*)$.
- Schrijft **twee afzonderlijke JSON-certificaten**:
  - `Integration/RubanTrefoilTubeCertificate.json`
  - `Integration/RubanCinquefoilTubeCertificate.json`

#### [NEW] [test_ruban_tube_injectivity.py](file:///c:/workspace/projects/SST-Lean/Verification/test_ruban_tube_injectivity.py)
Snelle G6-regressietests voor beide families: gecertificeerde kleine stralen slagen lokaal én niet-lokaal; $a = 0.16$ en $a = 0.42$ worden op zowel trefoil als cinquefoil hard verworpen met een exact nagerekende overlapgetuige $\|\Phi_1 - \Phi_2\| < 10^{-12}$.

---

### Story 3 · Araya Day & Beenakker — Hamiltoniaanse Krein-signatuur & Floquet-multiplier tracker

**Doel:** Formaliseer de Krein-signatuur- en Floquet-instabiliteitsmechaniek conditioneel op een aantoonbaar Hamiltoniaanse/symplectische gereduceerde dynamica, en bouw een herbruikbare tracker die alleen vrijgegeven wordt ná een geslaagde Story 1 (Lee) Kelvin-identificatiegate.

#### [NEW] [KreinFloquetStabilityContract.md](file:///c:/workspace/projects/SST-Lean/Verification/KreinFloquetStabilityContract.md)
- Pint PDF SHA-256 `48dc5ec579c8f4ea53cdcdb53604bd14bef5ad4cd3d81b9d87b07b13924c3fe5` en koppelt rechtstreeks aan:
  - [`Verification/EulerImpulseReduction.lean`](file:///c:/workspace/projects/SST-Lean/Verification/EulerImpulseReduction.lean) (niet-gedegenereerde, Cartan-gesloten gereduceerde KKS-2-vorm `kksQuotientForm`);
  - `SST_CANON-v0.8.36-research-track.tex` (`subsec:rt_kam_floquet_normal_form`, verg. `eq:rt_kam_reduced_floquet_multipliers`–`eq:rt_kam_floquet_residual`).
- **Verplichte voorwaarden en beslisregels:**
  1. **Upstream-gate:** elke Ruban-Floquet-interpretatie vereist `pre_floquet_kelvin_gate == PASS` uit Story 1 en geldige normaalbuis-toelating uit Story 2.
  2. **Hamiltoniaanse verificatie:** vóór enige Krein-signatuurtoekenning wordt symplectische structuur getoetst: $\|M^\top J M - J\|_F / \|J\|_F \le \varepsilon_{\text{symp}}$ (standaard $10^{-8}$) voor een monodromiematrix $M$ (of $\|H^\dagger \eta - \eta H\|_F / \|H\|_F \le \varepsilon_{\text{pH}}$ in continue tijd). Bij overschrijding volgt `NOT_HAMILTONIAN_KREIN_BLOCKED`.
  3. **Signatuur- en botsingstracking bij variërende kernradius of twist:** voor elke behouden niet-triviale modus met $|\mu_j| = 1$ (na projectie van translatie-, rotatie-, gauge- en tijdverschuivingsnulmoden) wordt de Krein-signatuur $\kappa(\mu_j) = \operatorname{sgn}(-i v_j^\dagger J v_j) \in \{+1, -1\}$ gevolgd. Naderende paren met tegengestelde signatuur ($\kappa_1 \kappa_2 = -1$) worden gemarkeerd als Krein-botsingskandidaat.
  4. **Weerleggingsregel:** een reproduceerbaar eigenwaardepaar buiten de eenheidscirkel ($|\mu| > 1 + \delta_{\mathrm{Fl}}$ met wederkerige partner $1/|\mu|$ en convergentie over integratietolerantie, eindige-differentie-stap $\varepsilon_{\mathrm{FD}}$ en roosterresolutie) geeft status `LINEAR_STABILITY_REFUTED_FOR_ORBIT` (uitsluitend voor die specifieke baan).
  5. **Niet-overdrachtsgrens:** geen overname van het BEC-fononkanaal, GOE/GUE-niveaustatistiek of $P_{\mathrm{unstable}} = \operatorname{erf}(\xi)$ naar incompressibele Euler-dynamica.

#### [NEW] [HamiltonianKreinStability.lean](file:///c:/workspace/projects/SST-Lean/Verification/HamiltonianKreinStability.lean)
Kernel-geverifieerde Lean 4-module (zonder `sorry`, alleen de 3 standaardaxioma's):
- **Pseudo-Hermitische operator- en Krein-theorie (continue tijd, Araya Day & Beenakker §§II–III):**
  - `IsPseudoHermitian η H` ($H^\dagger \eta = \eta H$ voor Hermitische $\eta$), Krein-inproduct $\langle u, \eta v \rangle$.
  - `pseudoHermitian_krein_orthogonal`: voor $H\psi_1 = \varepsilon_1 \psi_1$, $H\psi_2 = \varepsilon_2 \psi_2$ met $\varepsilon_1 \ne \bar\varepsilon_2$ geldt $\langle \psi_1, \eta \psi_2 \rangle = 0$ (verg. 2.5).
  - `pseudoHermitian_complex_eigenvalue_zero_norm`: $\operatorname{Im}\varepsilon \ne 0 \implies \langle \psi, \eta \psi \rangle = 0$ (verg. 2.6).
- **Symplectische Floquet-monodromietheorie (discrete tijd, voor Ruban-RPO's):**
  - `IsSymplecticMatrix J M` ($M^\dagger (-i J) M = -i J$ voor reële scheef-symmetrische $J$ met $J^2 = -I$).
  - `symplectic_krein_orthogonal`: voor $M v_1 = \mu_1 v_1$, $M v_2 = \mu_2 v_2$ met $\bar\mu_1 \mu_2 \ne 1$ geldt $\langle v_1, (-i J) v_2 \rangle = 0$.
  - `symplectic_off_unit_circle_zero_krein_norm`: $|\mu| \ne 1 \implies \langle v, (-i J) v \rangle = 0$.
  - **Formele weerlegging van lineaire stabiliteit:** `floquet_multiplier_outside_unit_circle_refutes_stability` — als $M v = \mu v$ met $v \ne 0$ en $|\mu| > 1$, dan geldt $\|M^n v\| = |\mu|^n \|v\|$ en dus $\forall C > 0, \exists n \in \mathbb{N}, \|M^n v\| > C$ (geen uniforme begrensde baan van het gelineariseerde systeem).
- **Exact $2 \times 2$ Krein-botsingsmodel (verg. 5.1–5.2 & B12):**
  - $H_{\mathrm{eff}}(E_a, E_j, w) = \begin{pmatrix} E_j & w \\ -\bar w & E_a \end{pmatrix}$ met $\eta = \operatorname{diag}(1, -1)$: exacte karakteristieke vergelijking, bifurcatie bij $|E_a - E_j| = 2|w|$, reële eigenwaarden met tegengestelde Krein-signatuur voor $|E_a - E_j| > 2|w|$, en exact complex paar $\frac{E_a+E_j}{2} \pm i\sqrt{|w|^2 - (E_a - E_j)^2/4}$ met nul-pseudonorm voor $|E_a - E_j| < 2|w|$.
  - Vergelijking (B12) halve-cirkel-somregel: $\int_{a-2|w|}^{a+2|w|} \frac12\sqrt{4|w|^2 - (E-a)^2}\,dE = \pi |w|^2$ (of de exacte algebraïsche/symmetrische versie via `Mathlib` integralen).
- **Koppeling met `EulerImpulseReduction` & niet-overdrachtsgrens:**
  - Koppelt expliciet aan `EulerImpulseReduction.kksQuotientForm_skew` en `kksQuotientForm_nondegenerate` als noodzakelijke Hamiltoniaanse voorwaarde, en legt `BECPhononProbabilityTransfersToIncompressibleEuler : Prop := False` formeel vast.

#### [NEW] [krein_floquet_tracker.py](file:///c:/workspace/projects/SST-Lean/Verification/krein_floquet_tracker.py)
Herbruikbare Python Krein-signatuur- en Floquet-multiplier-tracker:
- **Kernfuncties:**
  - `check_symplectic_defect(M, J, tol=1e-8)` en `check_pseudo_hermitian_defect(H, eta, tol=1e-8)` — harde voorpoort; blokkeert Krein-classificatie op niet-Hamiltoniaanse matrices.
  - `classify_floquet_spectrum(M, J, unit_tol=1e-6, symp_tol=1e-8)` — berekent eigenwaarden $\mu_j$, scheidt eenheidscirkel-modes ($||\mu_j| - 1| \le \text{unit\_tol}$) van buiten-cirkel-modes, berekent genormaliseerde Krein-signaturen $\kappa_j = \operatorname{sgn}(-i v_j^\dagger J v_j)$ (incl. degeneratie-detectie nabij botsingspunten).
  - `track_parameter_sweep(param_values, monodromy_fn, J, ...)` — volgt eigenwaarden en Krein-signaturen over een parameter-sweep (bijv. kernradius $a$ of twist $\tau$), identificeert naderende tegengestelde-signatuurparen, legt het exacte botsingsvenster en uittreden buiten $S^1$ vast, en eist reproduceerbaarheid over twee onafhankelijke discretisatie-/integratieniveaus voordat `LINEAR_STABILITY_REFUTED_FOR_ORBIT` wordt afgegeven.
- **Ingesloten validatie- en negatieve-controle-cases (schrijft `Integration/KreinFloquetTracker_Evidence.json`):**
  1. Canonieke $4\times 4$ symplectische Krein-botsing (parametriseert een twist/koppelingssweep over de botsingsdrempel: tegengestelde signaturen $\to$ wederkerig kwartet buiten $S^1$ $\to$ `LINEAR_STABILITY_REFUTED_FOR_ORBIT`).
  2. Zelfde-signatuur vermeden kruising (parametriseert twee modes met gelijke signatuur $\kappa_1 = \kappa_2 = +1$: eigenwaarden stoten elkaar af en blijven op $S^1$).
  3. Niet-Hamiltoniaanse dissipatieve controle ($M^\top J M \ne J$): tracker weigert Krein-toekenning (`NOT_HAMILTONIAN_KREIN_BLOCKED`).
  4. Numerieke verificatie van Araya Day & Beenakker verg. (B12) en (3.6) ($n_a + n_{\mathrm{pairs}} = \kappa$) op het $2\times 2$ en $(N+1)\times(N+1)$ model (expliciet gelabeld als *BEC-modelreferentie, niet overdraagbaar naar Euler*).
  5. Gate-koppelingstest: `require_lee_gate(evidence_path)` blokkeert elke Ruban-Floquet-sweep-status indien Story 1's `pre_floquet_kelvin_gate != "PASS"`.

#### [NEW] [test_krein_floquet_tracker.py](file:///c:/workspace/projects/SST-Lean/Verification/test_krein_floquet_tracker.py)
Snelle G6-regressietests voor alle vijf bovenstaande mechanismen en foutpaden.

---

### Story 4 · Yang — Volumetrische maximale-rek resolutiegate & `T065` symmetrische-rek verscherping

**Doel:** Voeg de maximale symmetrische rek $\|(\nabla u + \nabla u^\top)/2\|_\infty$ toe als verplichte resolutiecontrole naast piekvorticiteit voor volumetrische Ruban-runs, en verscherp `T065`'s relatieve-energiestelling in Lean naar de symmetrische rektensor.

#### [NEW] [YangStrainResolutionContract.md](file:///c:/workspace/projects/SST-Lean/Verification/YangStrainResolutionContract.md)
- Pint PDF SHA-256 `07915cdead9308af9254098e2cad234d35c405bd0650007f8a6d4ec83cc5d038` en de exacte scope van Yang Stelling 3.1, Gevolg 5.1 en Propositie 5.1:
  - Axisymmetrisch zonder swirl, $U_0 \in B^{5/4}_{12,1}(\mathbb{R}^3) \cap L^2(\mathbb{R}^3)$, vorticiteit continu met compacte drager en glad buiten de oorsprong (niet overal glad, niet in $H^s$ voor $s > 5/2$).
  - $\sup_{t < T_*} \|\Omega(t)\|_\infty < \infty$, terwijl in de oorsprong $\Omega(t, 0) = 0$ en $DU(t, 0) = \lambda(t)\operatorname{diag}(1, 1, -2)$ puur symmetrische rek is met $\lambda(t) \asymp \|S(t)\|_\infty \asymp \|DU(t)\|_\infty \asymp (T_* - t)^{-1}$.
- Definieert de **Volumetrische Ruban Rek-Resolutiegate**:
  - Meet op elk tijdstip over het gehele 3D-rooster (niet alleen op puntmarkers!):
    $$\|\omega(t)\|_\infty = \max_x \|\omega(t, x)\|_2, \qquad \|S(t)\|_{\infty,\mathrm{op}} = \max_x \max_{i=1,2,3} |\lambda_i(S(t, x))|, \qquad \|S(t)\|_{\infty,F} = \max_x \|S(t, x)\|_F$$
    waar $S = \frac12(\nabla u + \nabla u^\top)$, plus de geïntegreerde rek $\int_0^T \|S(t)\|_{\infty,\mathrm{op}}\,dt$ naast de BKM-integraal $\int_0^T \|\omega(t)\|_\infty\,dt$.
  - Roosterverfijning over $\ge 3$ resoluties $N_1 < N_2 < N_3$: zowel piekvorticiteit als maximale rek moeten aan de fijnste relatieve veranderingstolerantie en orde-eis voldoen.
  - **Beslisregel:** als $\|S\|_\infty$ niet convergeert bij roosterverfijning (zelfs als $\|\omega\|_\infty$ wel lijkt te convergeren!), blijft kernstabiliteit verplicht `UNDECIDED_UNCONVERGED_STRAIN`. Dit is een resolutiecontrole, **geen** bewijs voor een singulariteit in de Ruban-trefoil.

#### [NEW] [StrainResolutionGate.lean](file:///c:/workspace/projects/SST-Lean/Verification/StrainResolutionGate.lean)
Kernel-geverifieerde Lean 4-module (zonder `sorry`, alleen de 3 standaardaxioma's), rechtstreeks gekoppeld aan [`SST/FiniteCore/VortexStability.lean`](file:///c:/workspace/projects/SST-Lean/SST/FiniteCore/VortexStability.lean) (`T065`):
- **Symmetrische rek- en scheef-symmetrische vorticiteitsdecompositie op `EulerSpace3`:**
  - `symmetricStrain (D : EulerSpace3 →L[ℝ] EulerSpace3) : EulerSpace3 →L[ℝ] EulerSpace3 := (1/2 : ℝ) • (D + D.adjoint)`
  - `skewVorticityPart (D : EulerSpace3 →L[ℝ] EulerSpace3) : EulerSpace3 →L[ℝ] EulerSpace3 := (1/2 : ℝ) • (D - D.adjoint)`
  - Bewijst `inner_skewVorticityPart_self_eq_zero`: $\langle w, A(D) w \rangle = 0$ en `inner_eq_symmetricStrain_inner`: $\langle w, D w \rangle = \langle w, S(D) w \rangle$.
- **Verscherping van `T065` (`VortexStability.lean`):**
  - `relativeEnergy_derivative_bound_of_strain` en `relativeEnergy_le_exp_of_strain`: bewijst dat de relatieve-energieproductie `-relativeProduction u v q` en de Grönwall-exponent `exp((2 * K_S) * (t₁ - t₀))` uitsluitend gestuurd worden door een bovengrens `‖symmetricStrain (fderiv ℝ (fun y => v (t, y)) x)‖ ≤ K_S` (met `‖symmetricStrain D‖ ≤ ‖D‖`, dus strikt scherper én precies tonend waarom het de *rek* is die energie-groei aandrijft!).
- **Scheiding tussen begrensde vorticiteit en onbegrensde rek (Yang verg. 3.6):**
  - `yangOriginGradient (λ : ℝ) : EulerSpace3 →L[ℝ] EulerSpace3` met diagonaal `diag(λ, λ, -2λ)`.
  - Bewijst `yangOriginGradient_trace_zero` (incompressibel), `yangOriginGradient_skew_zero` (nul vorticiteit!), en `yangOriginGradient_strain_opNorm` ($\|S(D(\lambda))\| = 2|\lambda|$).
  - Gevolg `bounded_vorticity_does_not_bound_strain`: voor elke $M > 0$ bestaat er een divergentievrije lineaire snelheidsgradiënt met vorticiteitsdeel $0$ maar symmetrische reknorm $> M$.
- **Yang Riccati-vergelijking (§4.3, verg. 4.7):**
  - `riccati_blowup_upper_bound`: voor een gladde $Z : [0, T) \to (0, \infty)$ met $Z'(t) \ge c Z(t)^2$ ($c > 0$) geldt $1/Z(0) - 1/Z(t) \ge c t$, dus $t < 1/(c Z(0))$ en $Z(t) \ge (1/Z(0) - c t)^{-1}$.
- **Formele volumetrische resolutiegate:**
  - `inductive VolumetricCoreVerdict | resolvedWithinHorizon | undecidedUnconvergedStrain | undecidedUnconvergedVorticity | undecidedBoth`
  - Bewijst `unconvergedStrain_yields_undecided` (ook wanneer vorticiteit wél binnen tolerantie convergeert) en `UnconvergedStrainProvesTrefoilSingularity : Prop := False`.

#### [NEW] [volumetric_strain_gate.py](file:///c:/workspace/projects/SST-Lean/Verification/volumetric_strain_gate.py)
Uitvoerbare FP64 Python volumetrische rek-monitor & resolutiegate (architecturaal compatibel met `A047 v0.5.4`'s low-memory half-spectrum `Field` in `memory_euler.py` zonder A047 te muteren):
- **Geheugenvriendelijke exacte globale reknorm (slab-gewijs):**
  - Berekent uit een half-spectrum snelheidsveld $\hat u$ (vorm `(3, N, N, N//2+1)`) de 6 unieke componenten van de symmetrische rektensor $S_{ij} = \frac12(\partial_j u_i + \partial_i u_j)$ via rFFT-afgeleiden, en evalueert per $x$-slab de exacte spectrale operatornorm $\max_i |\lambda_i(S)|$ via de analytische trigonometrische Cardano-formule voor $3 \times 3$ reële symmetrische matrices (geverifieerd op $10^{-14}$ tegen `numpy.linalg.eigvalsh`) plus Frobenius-norm $\|S\|_F$ en spoorresidu $|\operatorname{tr}(S)|$!
- **Resolutiegate over een 3-laags ruimtelijke ladder $N_1 < N_2 < N_3$:**
  - Past dezelfde relatieve-veranderings- en orde-controle uit `A047/sst_bkm/resolution.py` toe op **alle vier** grootheden: `omega_max`, `bkm_integral`, `strain_op_max`, `strain_integral`.
  - Geeft `UNDECIDED_UNCONVERGED_STRAIN` zodra `strain_op_max` of `strain_integral` niet convergeert, ongeacht `omega_max`.
- **Controles & volumetrische Ruban-run (schrijft `Integration/VolumetricRubanStrainGate_Evidence.json`):**
  1. Analytische Taylor–Green-vortex (exacte bekende $\|\omega\|_\infty$ en $\|S\|_{\infty,\mathrm{op}}$).
  2. Yang-geïnspireerde nul-vorticiteit / hoge-rek tegenproef (axisymmetrisch paar wervelringen met $\omega(0) = 0$, begrensde $\|\omega\|_\infty$ en gecontroleerd groeiende $\|S(0)\|_{\mathrm{op}}$ bij verscherpende schaal).
  3. Volumetrische Ruban `T(2,3)` Euler-ladder gezaaid uit de gepinde fixture [`RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz`](file:///c:/workspace/projects/SST-Lean/Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz) (snelle default-smoke $N \in \{16, 24, 32\}$, $T = 0.003$, plus CLI `--ladder 32,48,64` optie), met volledige uitvoer van zowel `omega_max` als `strain_op_max` / `strain_frob_max` en het eerlijke resolutieoordeel.

#### [NEW] [test_volumetric_strain_gate.py](file:///c:/workspace/projects/SST-Lean/Verification/test_volumetric_strain_gate.py)
Snelle G6-regressietests:
- Exacte Cardano $3\times 3$ eigenwaarde-pariteit t.o.v. `eigvalsh` ($< 10^{-13}$).
- Taylor–Green exacte analytische piekrek en piekvorticiteit.
- Synthetische gate-test: convergerende `omega_max` + divergerende `strain_op_max` $\implies$ verplicht `UNDECIDED_UNCONVERGED_STRAIN`.
- Volumetrische Ruban $N = 16$ rooktest: divergentievrij, eindige `strain_op_max > 0`, en $\operatorname{tr}(S) \approx 0$.

---

## Terugkoppeling op bestaande `SST_T001–T081`-families

| Bestaande familie(s) | Relatie met dit epic | Wijziging in `SST/` of register? |
|---|---|---|
| `T009`, `T015`, `T017–T018` | Hergebruik van Euler-energie, heliciteit en Kelvin-circulatie als referentiekader voor Stories 1, 3 en 4. | Geen |
| `T036`, `T047`, `T049`, `T056` | Story 2 bouwt voort op `T036` (`RubanTubularCertificate`) en `T056` (`TorusCenterline`/`TorusTubularCertificates`) om `T(2,5)` van globale Federer-reach en afzonderlijke seed-certificaten te voorzien. | Geen (alle nieuwe code in `Verification/`) |
| `T061–T065` | Primaire ankerreeks: Story 4 verscherpt `T065`'s relatieve-energiestelling naar symmetrische rek en voegt een volumetrische resolutiegate toe; Story 3 koppelt aan `EulerImpulseReduction` (KKS) en T064/T065. | Geen (hergebruik via imports in `Verification/`) |
| `T080` | Alle vier de benchmark- en falsificatiegates versterken het T080-falsificatiepatroon (vooraf vastgelegde observabelen en harde verwerpings-/onbeslistregels). | Geen |
| `T001–T008`, `T019–T035`, `T037–T045`, `T058–T060`, `T066–T079`, `T081` | **Onaangeraakt.** Geen van de vier preprints levert onafhankelijke elektronschalen, $\alpha$, massa, lading, spin-½, magnetisch moment of relativistische sluiting. | Geen |

---

## Verification Plan

### Geautomatiseerde checks (per story en bij epic-afronding)

Na **elke** afzonderlijke story (in volgorde Story 1 → 2 → 3 → 4) draaien we:

1. **Gerichte Lean-build (zero warnings, zero `sorry`) + axioma-audit:**
   - Story 1: `lake env lean -DwarningAsError=true Verification/LeeSwirlingVortexBenchmark.lean`
   - Story 2: `lake env lean -DwarningAsError=true Verification/RubanCinquefoilTubularCertificate.lean`
   - Story 3: `lake env lean -DwarningAsError=true Verification/HamiltonianKreinStability.lean`
   - Story 4: `lake env lean -DwarningAsError=true Verification/StrainResolutionGate.lean`
   - Per module: expliciete `#print axioms`-verificatie op alle hoofdstellingen (uitsluitend subsets van `{propext, Classical.choice, Quot.sound}`).
2. **Gerichte Python unit- en benchmark-runs:**
   - Story 1:
     - `python -B -m unittest -v Verification/test_lee_q_vortex_benchmark.py`
     - `python -B Verification/lee_q_vortex_benchmark.py --out Integration/LeeQ_Vortex_Benchmark_Evidence.json`
   - Story 2:
     - `python -B -m unittest -v Verification/test_ruban_tube_injectivity.py`
     - `python -B Verification/ruban_tube_injectivity_certifier.py --trefoil-out Integration/RubanTrefoilTubeCertificate.json --cinquefoil-out Integration/RubanCinquefoilTubeCertificate.json`
   - Story 3:
     - `python -B -m unittest -v Verification/test_krein_floquet_tracker.py`
     - `python -B Verification/krein_floquet_tracker.py --lee-evidence Integration/LeeQ_Vortex_Benchmark_Evidence.json --out Integration/KreinFloquetTracker_Evidence.json`
   - Story 4:
     - `python -B -m unittest -v Verification/test_volumetric_strain_gate.py`
     - `python -B Verification/volumetric_strain_gate.py --out Integration/VolumetricRubanStrainGate_Evidence.json`
3. **Volledige `SST-Lean` certificeringsgate G0–G6 (verplicht na elke story):**
   ```powershell
   $env:LEAN_NUM_THREADS = "1"
   python -B Verification/certify.py --report .lake/certification/<story-tag>-windows/CERTIFICATE.json --evidence-dir .lake/certification/<story-tag>-windows
   ```
   (Verifieert dat G0–G6 volledig `PASS` blijven, alle bestaande 175+ én alle nieuwe `Verification/test_*.py` regressietests slagen, en `THEOREM_REGISTRY.json` + `SST/` volledig ongestoord blijven.)
4. **Documentatie in `VALIDATION.md`:**
   - Leg de waargenomen resultaten per story vast in `VALIDATION.md` (met expliciete vermelding dat `G7`, `G8`, `G9`, Linux/GPU-lanes en een onafhankelijke Lean 4.37.0-herbouw van Uyar op `NOT_RUN` staan).

### Handmatige reviewpunten (vóór uitvoering)

- Bevestig dat de volgorde `Story 1 (Lee) → Story 2 (Uyar) → Story 3 (Araya Day & Beenakker) → Story 4 (Yang)` en de strikte `SST-Lean`-only locatie akkoord zijn.
- Geef aan of je na elke story een automatische git-commit wilt, of liever eerst alles ongecommit in de werkboom wilt inspecteren (standaard: geen commits zonder expliciet verzoek).
