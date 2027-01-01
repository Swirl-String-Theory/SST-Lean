# Implementatieplan (v2 · Canon- en Workbench-verankerd) · Bredere SST-formalisering in `SST-Lean` (`SST_T082`–`SST_T097`)

## Doel en actuele baseline (stand per 25 december 2026)

De acht gevraagde onderzoeksdomeinen komen uit sectie 7 van [T060-T080.plan.md](file:///C:/workspace/projects/SST-Lean/.cursor/plans/T060-T080.plan.md#L406-L421). Dit bijgewerkte plan verbindt de actuele `SST-Lean`-baseline (`HEAD` `edff5262`: **78** geregistreerde families `SST_T001`–`SST_T081`, **2.226** declaraties, **135** kernel-gereplayde modules, **196/196** Python-tests op `G0–G6`) rechtstreeks met de zeven strikt read-only geraadpleegde primaire SST-bronnen:

| Externe bron (strikt read-only) | Geverifieerde identiteit / rol voor formalisering |
|---|---|
| [SST_CANON-v0.8.36.tex](file:///C:/workspace/projects/SwirlStringTheory/SST-CANON/been_processed/v0.8.36/SST_CANON-v0.8.36.tex) | `8.521` regels · LF-SHA-256 `b3736bbf0f32d496a3fad282628b8fdd0102e2f115c8bd22f91b424ab7023419` — **exact byte-identiek** aan de gepinde commit `38fc8c3e...` in [CANON_MAPPING.json](file:///C:/workspace/projects/SST-Lean/CANON_MAPPING.json) |
| [SST_CANON-v0.8.36-research-track.tex](file:///C:/workspace/projects/SwirlStringTheory/SST-CANON/been_processed/v0.8.36/SST_CANON-v0.8.36-research-track.tex) | `14.669` regels · LF-SHA-256 `f863dcd51ac75a3f8b56fa210eb022dfd1fd2a114061813d1855bbbb4d58afde` — **exact byte-identiek** aan `research_track` in `CANON_MAPPING.json` |
| [SwirlStringTheory/papers](file:///C:/workspace/projects/SwirlStringTheory/papers) | Primair wetenschappelijk corpus (`SST-00`–`SST-90`), met directe formaliseringstemplates in o.a. `SST-62`, `SST-73`, `SST-76`, `SST-77` (DOI `10.5281/zenodo.19589794`), `SST-81`, `SST-88`, `SST-89`, `SST-90` |
| [A_falsifiers](file:///C:/workspace/projects/SST-Workbench/01_research/A_falsifiers) | Blinde numerieke falsificatiegates (`A009`, `A015`, `A017–A018`, `A028`, `A030`, `A042`, `A044`, `A048`, `A050`, `A052`, `A055`, `A057`, `A059`, `A062`, `A064`, `A066–A067`, `A087–A088`) |
| [E_pipelines](file:///C:/workspace/projects/SST-Workbench/01_research/E_pipelines) | Multi-provider knoop-/eigenmode-pijplijnen (`E010` PKLSA, `E011` SKLSA, `E012` Dynamic Eigenmode Extractor, `E013` Cross-Falsifier Campaign) |
| [A008_Twisted_Ruban_Seed_Generator](file:///C:/workspace/projects/SST-Workbench/02_libraries/A_knot_libraries/A008_Twisted_Ruban_Seed_Generator) | `Ruban_T23_TwistSweep_v0.3.0` (`B0 × m` geframede zaden; status `GEOMETRIC_CANDIDATE_NOT_CERTIFIED`) |
| [EulerTrajectoryResolutionGenerator_v0.4.0](file:///C:/workspace/projects/SST-Workbench/04_tools/A_geometry/4_A004_EulerGenerator/EulerTrajectoryResolutionGenerator_v0.4.0) | Evidence-plafond `GPU_FP32_SCREENING_ONLY`, DD32/FP64-pariteit op CUDA/Intel Arc en vereiste voor onafhankelijke FP64-pariteit |

> [!NOTE]
> **Directe winst uit de Canon-audit (dimensionale fout gevangen):** In [SST_CANON-v0.8.36.tex](file:///C:/workspace/projects/SwirlStringTheory/SST-CANON/been_processed/v0.8.36/SST_CANON-v0.8.36.tex#L7666-L7671) schrijft `eq:hamjac_bridge_appendix` $\partial_t\theta + \tfrac{m_{\mathrm{eff}}}{2}\|\mathbf{u}_\psi\|^2 + V_{\mathrm{eff}} + Q_{\mathrm{eff}} = 0$, waar de factor $\hbar$ vóór $\partial_t\theta$ ontbreekt (`[∂_t θ] = s⁻¹ ≠ J`). `SST_T093` formaliseert de dimensioneel exacte vorm $\hbar\,\partial_t\theta + \dots = 0$ (of $S = \hbar\theta$) en documenteert deze Canon-observatie zonder de read-only Canon te wijzigen.

`Meerdeeltjesdynamica` en `Kosmologie` (onderste twee rijen van §7 in `T060-T080.plan.md`, niet opgenomen in uw verzoek) blijven geparkeerd voor een latere golf (`SST_T098+`).

---

## User Review Required

> [!IMPORTANT]
> **Opheffing van `DEFERRED_RESEARCH` en ID-allocatie (`SST_T082`–`SST_T097`):**
> [DEFERRED_RESEARCH.md](file:///C:/workspace/projects/SST-Lean/Integration/DEFERRED_RESEARCH.md) parkeert de bredere SST-domeinen ná `T080` onder de regel *"No new broad programs without separate authorization"*. Uitvoering vereist uw akkoord voor een nieuw beslisrecord `Integration/Decisions/EXTENDED_SST_T082_T097_EXECUTE.json` dat `SST_T082`–`SST_T097` autoriseert.

> [!WARNING]
> **Epistemische en externe-bron-discipline (`Math ≠ Physics`):**
> Alle externe bronnen in `SST-Workbench` en `SwirlStringTheory` blijven strikt read-only. Nieuwe `SST_T082`–`SST_T097`-families gebruiken uitsluitend `{propext, Classical.choice, Quot.sound}`, nul `sorry`, behouden `empirical_status = "NOT_RUN"`, en eerbiedigen expliciet zowel de Canon-guards (`[CALIBRATED]`, `[DERIVED NEGATIVE]`, `[SPECULATIVE]`, `[OPEN]`) als de Workbench evidence-plafonds (`GPU_FP32_SCREENING_ONLY`, `GEOMETRIC_CANDIDATE_NOT_CERTIFIED`, `G7–G9 = NOT_RUN`).

---

## Open Questions

1. **Productie (`SST/` + `SST_T082–T097`) vs. staging (`Verification/`):** direct als productiemodules in `SST/` + registratie in `THEOREM_REGISTRY.json` (aanbevolen, conform `SST_T081`), of eerst stagen in `Verification/` zonder nieuwe `SST_T…`-ID's?
2. **Uitvoeringsvolgorde en reikwijdte:** alle 8 domeinen in de 4 afhankelijkheidsgolven hieronder, of eerst een geselecteerde deelset / ander startdomein?
3. **Commit-beleid per Story:** één git-commit per voltooide + `G0–G6`-gecertificeerde Story opnemen in de beslisrecord (zonder `git push`), of commits pas op uw expliciete verzoek per stap?
4. **Canon-locators in [CANON_MAPPING.json](file:///C:/workspace/projects/SST-Lean/CANON_MAPPING.json):** nu alle 46 nieuwe `SST_CANON-v0.8.36.tex` `\label{...}`-ankers exact op regelnummer en SHA-256 zijn geverifieerd (zonder de Canon-commit `38fc8c3e...` te wijzigen), wilt u (a) deze geverifieerde domein-ankers aan `CANON_MAPPING.json` toevoegen (aanbevolen voor maximale traceerbaarheid), of (b) alleen de huidige 20 locators hergebruiken?

---

## Geverifieerde `SST_CANON-v0.8.36`-ankers (exacte regelnummers voor `CANON_MAPPING.json`)

Alle onderstaande ankers zijn geverifieerd tegen het gepinde bestand (`LF-SHA-256 = b3736bbf...`) conform `check_locator()` in [certify.py](file:///C:/workspace/projects/SST-Lean/Verification/certify.py#L194-L202):

| Story / Domein | Geverifieerde `\label{...}`-ankers in `SST_CANON-v0.8.36.tex` | Aanvullende Research-Track / Paper / Workbench-ankers |
|---|---|---|
| **1 · Symplectisch** (`T082–T083`) | `eq:chronos_kelvin_basic` (L2075), `eq:chronos_kelvin_clock` (L2088), `eq:action_phase_mass_shell_hamiltonian` (L4914), `eq:action_phase_shape_extremum_equivalence` (L5007) | RT L4600 (`eq:rt_kam_hamiltonian_split`), L5044 (`eq:rt_kam_lia_hamiltonian`), L9926–10140 · `A088`, `A031`, `A042`, `A067`, `A004_EulerGen v0.4.0`, `SST-81` |
| **2 · Relativiteit** (`T084–T085`) | `eq:clock_foliation_vector` (L5062), `eq:clock_sector_action` (L5086), `eq:c13_constraint` (L5123), `eq:eaether_tensor_speed` (L5141), `eq:c13_internal_identity` (L5153), `eq:canonical_emg_clock_optical_closure` (L5364), `eq:canonical_pressure_optical_locking` (L5557) | RT L9697–10336 (`sec:rt_relativity_emergence_ladder`) · `A009`, `A044`, `A050`, `A069`, `SST-62` |
| **3 · Zwaartekracht** (`T086–T087`) | `eq:poisson_clock` (L5101), `eq:effective_gravity_clock` (L5108), `eq:canonical_sst_grav_force_density` (L5298), `eq:canonical_weak_gravity_closure` (L5326), `eq:swirl_pressure_law` (L3639), `eq:canonical_gswirl_emg_closure` (L5378), `eq:canonical_gswirl_compton_reduction` (L5388) | RT L9476–9615 (`sec:rt_no_monopole_transport_stress_audit`), L10337 (`sec:rt_compton_horn_balance_angle`) · `A017`, `A018`, `A062`, `SST-73` |
| **4 · Straling** (`T088–T089`) | `eq:rad_lagrangian` (L3441), `eq:vector_wave_Aeff` (L3450), `eq:rad_normalization_invariance_v0832` (L3495), `eq:maxwell_like_identities` (L3522), `eq:material_swirl_tonic_link_guard` (L1695), `eq:dispersion` (L3210) | RT L7807 (`eq:rt_dfc_blind_transverse_dispersion`), L7856 (`eq:rt_dfc_radiation_hamiltonian`), L10238, L10786 (`eq:rt_kelvin_bending_dispersion_guard`) · `A015`, `A044`, `A052`, `A085`, `SST-89` |
| **5 · Geometrische fase** (`T090–T091`) | `eq:material_swirl_tonic_stokes` (L1627), `eq:material_swirl_tonic_holonomy` (L1659), `eq:material_swirl_tonic_nogauge` (L1674), `eq:canon_gauge_dimension_guard` (L5823), `eq:zeta3_result` (L3245), `eq:canon_curl_eigenproblem` (L3306) | RT L1860, L12447 (`eq:rt_link_plaquette_holonomy`) · `A028`, `A030` (G1–G4), `A048`, `A064`, `A066`, `E012`, `A008` |
| **6 · Kwantummechanica** (`T092–T093`) | `eq:rt_phase_rate_equation` (L5793), `eq:madelung_ansatz_appendix` (L7641), `eq:schrodinger_bridge_appendix` (L7658), `eq:continuity_bridge_appendix` (L7663), `eq:hamjac_bridge_appendix` (L7669), `eq:quantum_potential_appendix` (L7677), `eq:two_component_bridge` (L7711) | Canon L3975–4074 & L6704–6755 (delay mode selection) · `A041`, `A042`, `A067`, `SST-54/55/60/70/72` |
| **7 · Verstrengeling** (`T094–T095`) | `eq:pauli_barrier_regularized` (L6286) + `eq:swirl_clock`, `eq:circulation_quantum` | **`SST-77`** (`SST77_revised_final.tex`, `eq:OAB_def`, `eq:OAB_angled`, `eq:stability`, `eq:C_triangle`, §16 4-laags gap) · **`SST-76`** (`E_SST(Φ) = -A_SST cos Φ`) · `A051`, `A078` |
| **8 · Deeltjesfamilies** (`T096–T097`) | `eq:SL_torus_pq` (L2966), `eq:chi_def` (L2978), `eq:E_chi` (L2991), `eq:SL_phys_pq1` (L3007), `eq:pure_geometric_mass_baseline` (L7535), `eq:M0_me_quarter_reduction` (L7544), `eq:explicit_kernel` (L7562), `eq:baryon_additive_branch` (L7595) | Canon `tab:particle_candidate_mapping` (L6242) · RT L46–198, L1433 · `A043`, `A054–A055`, `A057`, `A059`, `A082`, `A087`, `E010–E013`, `SST-88`, `SST-90` |

---

## Architectuur en afhankelijkheidsgraaf (4 Golven · 8 Stories · `SST_T082`–`SST_T097`)

```mermaid
flowchart TD
    Base["Baseline SST_T001–SST_T081 + Verification (KKS / Krein / T25)"]

    subgraph W1["Golf 1 · Fundamentele dynamica en ruimtetijd"]
        S1["Story 1 · Symplectisch (SST_T082–T083)"]
        S2["Story 2 · Relativiteit (SST_T084–T085)"]
    end

    subgraph W2["Golf 2 · Veldtheorie, gravitatie en straling"]
        S3["Story 3 · Zwaartekracht (SST_T086–T087)"]
        S4["Story 4 · Straling (SST_T088–T089)"]
    end

    subgraph W3["Golf 3 · Geometrische fase en kwantumraamwerk"]
        S5["Story 5 · Geometrische fase (SST_T090–T091)"]
        S6["Story 6 · Kwantummechanica (SST_T092–T093)"]
    end

    subgraph W4["Golf 4 · Verstrengeling en deeltjesfamilies"]
        S7["Story 7 · Verstrengeling (SST_T094–T095)"]
        S8["Story 8 · Deeltjesfamilies (SST_T096–T097)"]
    end

    Base --> S1
    Base --> S2
    S1 --> S2
    S2 --> S3
    S1 --> S4
    S2 --> S4
    S1 --> S5
    S1 --> S6
    S4 --> S6
    S5 --> S6
    S6 --> S7
    S4 --> S7
    S3 --> S8
    S5 --> S8
    S6 --> S8
```

---

## Voorgestelde wijzigingen per Story

### Story 0 · Governance, Epic-structuur, Beslisrecord & Canon-locators

#### [NEW] `Integration/Decisions/EXTENDED_SST_T082_T097_EXECUTE.json`
- Legt uw autorisatie voor `SST_T082`–`SST_T097`, het commit-beleid per Story en het behoud van `empirical_status = "NOT_RUN"` / `RELEASE_QUALIFIED = false` vast.

#### [MODIFY] [DEFERRED_RESEARCH.md](file:///C:/workspace/projects/SST-Lean/Integration/DEFERRED_RESEARCH.md), [README.md](file:///C:/workspace/projects/SST-Lean/Integration/Decisions/README.md) & *(indien optie 4a gekozen)* [CANON_MAPPING.json](file:///C:/workspace/projects/SST-Lean/CANON_MAPPING.json)
- Verplaatst de 8 domeinen naar `ACTIVE_EXTENDED_ROADMAP (T082–T097)` en voegt de geverifieerde `SST_CANON-v0.8.36`-ankers toe zonder wijziging van het Canon-commit/SHA-256-pin.

#### [NEW] `.cursor/plans/epic_extended_sst_t082_t097/epic.plan.md` + `story01_*.plan.md` t/m `story08_*.plan.md`
- Volledige Epic + 8 Story-structuur conform het geldende plan-hygiënebeleid.

---

### Story 1 · Symplectische structuur (`SST_T082`, `SST_T083`)

**Bouwt voort op:** `T009–T010`, `T017`, `T064`, `T076`, plus directe promotie van [EulerImpulseReduction.lean](file:///C:/workspace/projects/SST-Lean/Verification/EulerImpulseReduction.lean), [ImpulseActionSpin.lean](file:///C:/workspace/projects/SST-Lean/Verification/ImpulseActionSpin.lean) en [HamiltonianKreinStability.lean](file:///C:/workspace/projects/SST-Lean/Verification/HamiltonianKreinStability.lean).

#### [NEW] `SST/Symplectic/CanonicalPoisson.lean` (`SST_T082`)
- Standaard symplectische structuur `J_{2n}`, symplectische groep `Sp(2n, ℝ)` (`Mᵀ J M = J`), canonieke Poisson-haak `{f, g}` (antisymmetrie, Leibniz, **Jacobi-identiteit**), Hamiltoniaanse stroming `d/dt (f ∘ z) = {f, H}`, energiebehoud en **Symplectische Noether-stelling** (`{G, H} = 0 ⇒ G` behouden).
- **Canon Action–Phase Mass-Shell Hamiltonian (`eq:action_phase_mass_shell_hamiltonian`, RT L9926–10140):** voor $H(P, I, q) = \sqrt{P^2 c^2 + E_0^2(I, q)}$ met $E_0 > 0$:
  - Exacte Hamilton-vergelijkingen $V = \partial H/\partial P = P c^2 / H$, $E_0 / H = \gamma(V)^{-1}$, en canonieke fase-snelheid bij **vaste impuls $P$**: $\left.\partial H/\partial I\right|_P = (E_0/H)(dE_0/dI) = \Omega_0 / \gamma(V)$;
  - **Fixed-Momentum Guard:** formeel bewijs dat differentiëren bij vaste snelheid $V$ het verkeerde resultaat $\gamma\Omega_0$ geeft ($\gamma\Omega_0 \neq \Omega_0/\gamma$ voor $V \neq 0$);
  - **Shape-Extremum & Hessian-Signature Preservation (`eq:action_phase_shape_extremum_equivalence`):** $\partial H/\partial q^a = 0 \iff \partial E_0/\partial q^a = 0$ en $\nabla_q^2 H|_* = (E_0/H)\nabla_q^2 E_0|_*$ (geen automatische afplatting/uitrekking uit de massaschil alleen).

#### [NEW] `SST/Symplectic/PointVortexHamiltonian.lean` (`SST_T082`)
- **Kirchhoff–Routh 2D puntvortex-Hamiltoniaan:** gewogen symplectische vorm $\omega_\Gamma = \sum_i \Gamma_i\,dx_i \wedge dy_i$, gewogen Poisson-haak $\{f, g\}_\Gamma$, logaritmische Hamiltoniaan $H = -\frac{1}{4\pi}\sum_{i<j}\Gamma_i\Gamma_j \ln\|r_i - r_j\|^2$.
- Exacte Noether-behoudswetten uit $E(2)$: $Q = \sum \Gamma_i x_i$, $P = \sum \Gamma_i y_i$ met centrale extensie $\{Q, P\}_\Gamma = \sum \Gamma_i$, hoekimpuls $L = \sum \Gamma_i(x_i^2 + y_i^2)$, en $\{H, Q\}_\Gamma = \{H, P\}_\Gamma = \{H, L\}_\Gamma = 0$.
- `D4`-schaalobstructie (`T066`/`T076`: klassieke symplectische structuur fixeert $\hbar$ niet) + `T001` 7-component SI-dimensies.

#### [NEW] `SST/Symplectic/VortexLiePoisson.lean` (`SST_T083`)
- Promoveert de volledige 3D continuüm KKS-symplectische reductie uit `Verification/EulerImpulseReduction.lean` naar `SST/`: `SolenoidalVariation`, Lie-haak `curl(η₁ × η₂)` + Jacobi, KKS 2-vorm `Ω_ω`, volledige kern `tangentKernel ω`, niet-gedegenereerde quotiëntvorm op `ReducedIsovorticalTangent ω`, Cartan-geslotenheid `dΩ_ω = 0`, hele-ruimte impulsbehoud (`P_hd`, `J_hd`), relatieve evenwichten ↔ KKS-Hamiltoniaanse stationariteit (`A088`), en groepssnelheidsrelatie `dE/ds = ⟨d, dP_hd/ds⟩ + ⟨Ω, dJ_hd/ds⟩`.
- **Helicity Casimir Theorem (`T010` + KKS):** formeel bewijs dat kinetische heliciteit $\mathscr{H}_{\mathrm{hel}}(\omega) = \int \langle u, \omega\rangle\,dx$ een **Casimir-invariant** is van de isovorticale Lie–Poisson-structuur ($d\mathscr{H}_{\mathrm{hel}}(\omega)[\mathrm{curl}(\eta \times \omega)] = 0$ voor elke $\eta \in \mathrm{SolenoidalVariation}$).
- Koppeling met `eq:chronos_kelvin_basic` / `eq:chronos_kelvin_clock` en het evidence-plafond van `A004_EulerGen v0.4.0` (`GPU_FP32_SCREENING_ONLY` ≠ wiskundig bewijs).

#### [NEW] `Integration/T082_SYMPLECTIC_POISSON.md`, `Integration/T083_VORTEX_LIE_POISSON_KKS.md`, `Verification/test_extended_symplectic.py`

---

### Story 2 · Relativiteit (`SST_T084`, `SST_T085`)

**Bouwt voort op:** `T004–T006`, `T068`, `T073`, `T081` ([Minkowski.lean](file:///C:/workspace/projects/SST-Lean/SST/Relativity/Minkowski.lean), [Rapidity.lean](file:///C:/workspace/projects/SST-Lean/SST/Relativity/Rapidity.lean)), `T082` (action–phase mass shell), Canon §`Relational Time Framework` + RT `sec:rt_relativity_emergence_ladder` + `A009`/`A044`/`A050`.

#### [NEW] `SST/Relativity/LorentzGroup.lean` (`SST_T084`)
- Volledige 3+1 Lorentz-groep $O(1,3)$ ($\Lambda^\top \eta \Lambda = \eta$, groepssluiting, inverse $\eta\Lambda^\top\eta$, $\det\Lambda = \pm 1$) en orthochrone subgroep $SO^+(1,3)$ ($\Lambda_{00} \ge 1, \det\Lambda = 1$).
- Algemene 3D Lorentz-boost `boost3D β` ($\|\beta\| < 1$), exact behoud van `minkowskiInner`, reductie tot `T081`, en **Thomas–Wigner-niet-commutativiteit** (twee orthogonale boosts commuteren niet en genereren een ruimtelijke rotatie).
- **Operationele vortex-atoom-radarcoördinaten (`sec:rt_relativity_emergence_ladder`):** $t_A = \tfrac{1}{2}(\tau_{\mathrm{recv}} + \tau_{\mathrm{emit}})$, $\ell_A = \tfrac{c}{2}(\tau_{\mathrm{recv}} - \tau_{\mathrm{emit}})$, tweerichtingssnelheid $c_A^{(2\mathrm w)} = c$, Alice–Bob Lorentz-kaart als functie van uitsluitend $u_{AB}$ (met expliciete **`A009` preferred-frame-falsifier** indien een residu afhangt van individuele substraatsnelheden), en **monometriciteits-criterium** ($g_{\mathrm{eff},A}^{\mu\nu} = \Omega_A^2 g_{\mathrm{eff}}^{\mu\nu}$ geeft identieke null-kegels).

#### [NEW] `SST/Relativity/WorldlineProperTime.lean` (`SST_T084`)
- Eigentijdintegraal langs $C^1$ tijdachtige wereldlijnen $\tau[x; t_0, t_1] = \int_{t_0}^{t_1} \mathrm{swirlClock}(\|x'(t)\|, c)\,dt$, **strikt tweelingeffect** ($\tau[x] \le t_1 - t_0$ met gelijkheid $\iff x' \equiv 0$), `SO⁺(1,3)`-invariantie van $d\tau$, en de **de Broglie wereldlijnfase-controle** uit RT L10057 ($d\Phi/dT = -E_0/(\hbar\gamma)$ vs. coördinaatfrequentie $\gamma E_0/\hbar$).

#### [NEW] `SST/Relativity/OpticalMetricPPN.lean` (`SST_T085`)
- **Einstein–Æther / khronometrische kloksector-koppeling (`eq:eaether_tensor_speed`, `eq:c13_internal_identity`):** $c_T^2 = c^2 / (1 - c_{13})$ met exact bewijs $c_T = c \iff c_{13} = c_1 + c_3 = 0$ (GW170817 multimessenger-gate).
- **Canon Bernoulli–Swirl-Clock locking (`eq:canonical_emg_clock_optical_closure`, `eq:canonical_pressure_optical_locking`):** uit $n_\gamma = S_t^{-1} = (1 - v^2/c^2)^{-1/2}$ en $\delta p_{\mathrm{swirl}} = -\tfrac{1}{2}\rho_F v^2$ volgt parameter-vrij op leidende orde $\delta n_\gamma = -\delta p_{\mathrm{swirl}} / (\rho_F c^2) + O(v^4/c^4)$ met exacte gecertificeerde resttermgrens.
- **Zwak-veld isotrope optische metriek met expliciete PPN-parameter $\gamma_{\mathrm{PPN}}$:**
  $$ds^2 = -\left(1 + \frac{2\Phi}{c^2}\right)c^2 dt^2 + \left(1 - \frac{2\gamma_{\mathrm{PPN}}\Phi}{c^2}\right)|dx|^2, \qquad n_{\mathrm{lin}}(r) = 1 - (1 + \gamma_{\mathrm{PPN}})\frac{\Phi(r)}{c^2}.$$
- **Exacte lichtafbuigingsintegraal (Born-benadering):** $\Delta\theta_{\mathrm{PPN}} = (1 + \gamma_{\mathrm{PPN}})\frac{2GM}{c^2 b}$ — expliciet scheidend GR ($\gamma_{\mathrm{PPN}} = 1 \Rightarrow 4GM/(c^2 b)$) van **puur scalaire Swirl-Clock-vertraging $n_\gamma = S_t^{-1}$ zonder ruimtelijke metriekterm ($\gamma_{\mathrm{PPN}} = 0 \Rightarrow 2GM/(c^2 b)$, exact de helft)**.
- **Exacte Shapiro-vertragingsintegraal:** $\Delta t_{\mathrm{Shapiro}} = (1 + \gamma_{\mathrm{PPN}})\frac{GM}{c^3}\ln\!\left(\frac{(x_E + r_E)(x_R + r_R)}{b^2}\right)$, verre-veld-benadering met foutgrens, en **Cassini PPN-falsificatiestelling** (`|γ_PPN - 1| ≤ 2.3 × 10⁻⁵` verwerpt elke pure klok-only `γ_PPN = 0`-route via `T080`).

#### [NEW] `Integration/T084_LORENTZ_PROPER_TIME.md`, `Integration/T085_OPTICAL_METRIC_DEFLECTION_SHAPIRO.md`, `Verification/test_extended_relativity.py`

---

### Story 3 · Zwaartekracht (`SST_T086`, `SST_T087`)

**Bouwt voort op:** `T001` (`CanonV0836.gravitation`, `swirlGravitation`), `T006`, `T015`/`T072` (`newtonKernel`), `T069` (`K = M_I c²/E₀`), `T070`, `T085`, Canon `eq:poisson_clock` / `eq:canonical_weak_gravity_closure` / `subsec:triadic_gravity_response_corollary`, RT `sec:rt_no_monopole_transport_stress_audit` (`SST-73`) en `A017`/`A018`/`A062`.

#### [NEW] `SST/Gravity/SwirlGradientPotential.lean` (`SST_T086`)
- **Klok- en swirldichtheidsgradiënt-brug (`eq:poisson_clock`, `eq:canonical_weak_gravity_closure`):** koppelt $S(x) = \sqrt{1 + 2\Phi/c^2}$ ($\nabla\Phi = c^2 S \nabla S$) en $\rho_m = \rho_E/c^2$ (`T006`) aan $\nabla^2\Phi = 4\pi G_{\mathrm{eff}}\rho_m$.
- **Newtons schillenstelling** (via `T015`/`T072`'s `newtonKernel`): buiten een bolsymmetrische compacte verdeling $\Phi(r) = -G_{\mathrm{eff}} M / r$, $\mathbf{g}(r) = -G_{\mathrm{eff}} M \hat{\mathbf{r}} / r^2$; binnen een uniforme holle schil $\mathbf{g} = 0$.
- **SST-73 / Research-Track No-Monopole & Pressure-Equivalence Theorem (`eq:rt_pressure_equivalence_euler_identity`, `eq:rt_transport_pressure_equivalence`, RT L9476–9573):**
  1. Voor gladde incompressibele Euler-stroming geldt $\partial_i\partial_j(\rho_F u_i u_j) = -\nabla^2 p$, zodat $\nabla^2 \Phi_{\mathrm{tr}} = \lambda \partial_i\partial_j(\rho_F u_i u_j) \implies \nabla^2(\Phi_{\mathrm{tr}} + \lambda p) = 0$ (identiteit met het lokale Euler-drukkanaal, geen nieuw langeafstandskanaal);
  2. **No-Monopole & No-Dipole Theorem:** voor elke gladde compact gedragen transport-spanningstensor $\Sigma_{ij} = \rho_F u_i u_j$ op een doos/$\mathbb{R}^3$ geldt exact $Q_0 = \int \partial_i\partial_j \Sigma_{ij}\,dV = 0$ en $Q_k = \int x_k \partial_i\partial_j \Sigma_{ij}\,dV = 0$, zodat bulk transport-stress hoogstens quadrupolair ($O(r^{-3})$) vervalt en **zonder scalaire dichtheidsbron $\rho_m$ of geëxciseerde rand geen Newtoniaanse $1/r^2$-kracht levert** (sluit direct aan op de `A017` $1/r$-monopool- en $Q = \tfrac{1}{2}\omega^2 - S:S$ pressure-Poisson-gates!).
- **Triadic Gravity-Response Separation (`subsec:triadic_gravity_response_corollary`, L5486–5595):** formele scheiding tussen $\mathcal{R}_{\mathrm{plume}}$, $\mathcal{R}_\gamma$ en $\mathcal{R}_\Pi$, plus de **v0.8.35 Energy-Closure Guard** ($\delta p_{\mathrm{swirl}}$ en $\delta \rho_E$ delen dezelfde SI-dimensie maar zijn verschillende constitutieve grootheden).

#### [NEW] `SST/Gravity/NewtonianLimit.lean` (`SST_T086`)
- Lage-snelheid / zwak-veld-expansie van de optische testdeeltjes-Lagrangiaan (`T085`) met uniforme gecertificeerde `O(v⁴/c², Φ²/c², |Φ| v²/c²)` resttermgrens: $L_{\mathrm{opt}}(x, v) = -m_0 c^2 + \tfrac{1}{2}m_0\|v\|^2 - m_0\Phi(x) + R_{\mathrm{PN}}$, en afleiding van de Newtoniaanse bewegingsvergelijking $\ddot{x} = -\nabla\Phi(x)$ + behouden specifieke mechanische energie $\tfrac{1}{2}\|v\|^2 + \Phi(x)$.

#### [NEW] `SST/Gravity/EquivalencePrinciple.lean` (`SST_T087`)
- **Universaliteit van Vrije Val (UFF / WEP) & `T069` $K$-koppeling:** scheidt $M_I$, $E_0/c^2$ en $M_G$; bewijst $a_A = -(M_{G,A}/M_{I,A})\nabla\Phi$, soort-onafhankelijkheid $\iff M_{G,A}/M_{I,A}$ constant, en voor $M_G = E_0/c^2$ de exacte Eötvös-parameter $\eta(A, B) = 2|K_A^{-1} - K_B^{-1}|/(K_A^{-1} + K_B^{-1})$ (met `T080` MICROSCOPE-falsifier $|\eta| < 10^{-15}$).
- **Canon `G_swirl` & Compton–Horn Balance-Angle Anti-Circularity Guard (`eq:canonical_gswirl_compton_reduction`, `eq:rt_balance_angle_pi_over_four`):** bewijst formeel dat $G_{\mathrm{swirl}} = v_* c^3 t_p^2 / (r_c M_e)$ via $r_c = v_*/\omega_c$, $\omega_c = M_e c^2/\hbar$ en $t_p^2 = \hbar G/c^5$ identiek inklapt tot geïmporteerde $G$ en dat $\tan^2 \phi_G = 1$ ($\phi_G = \pi/4$) een gekalibreerde diagnostiek is zonder onafhankelijke afleiding van $G$, plus de verwerping van de niet-dimensieloze Kelvin-hoek-ansatz (`eq:rt_rejected_kelvin_angle_ansatz`).

#### [NEW] `Integration/T086_SWIRL_GRAVITY_NEWTONIAN.md`, `Integration/T087_EQUIVALENCE_PRINCIPLE_GRAVITY_AUDIT.md`, `Verification/test_extended_gravity.py`

---

### Story 4 · Straling (`SST_T088`, `SST_T089`)

**Bouwt voort op:** `T068` (`D3`-dispersie), `T073` (Maxwell + Poynting), `T082`/`T084`, Canon §`Swirl--Electromagnetic Bridge` (`eq:rad_lagrangian`, `eq:vector_wave_Aeff`, `eq:rad_normalization_invariance_v0832`, `eq:material_swirl_tonic_link_guard`), RT `eq:rt_dfc_*` / `eq:rt_kelvin_bending_dispersion_guard`, en `A015`/`A044`/`A052`/`A085`/`SST-89`.

#### [NEW] `SST/Radiation/WavePropagation.lean` (`SST_T088`)
- Canon transversale stralings-Lagrangiaan $\mathcal{L}_{\mathrm{rad}} = \frac{\rho_{\mathrm{eff}}}{2}\|\partial_t \mathbf{A}_{\mathrm{eff}}\|^2 - \frac{K_\gamma}{2}\|\nabla\times\mathbf{A}_{\mathrm{eff}}\|^2$ (`eq:rad_lagrangian`), golfvergelijking met $c_\gamma^2 = K_\gamma / \rho_{\mathrm{eff}}$ (`eq:vector_wave_Aeff`), en 3D scalaire/Klein–Gordon-PDE $\partial_t^2 \phi - c^2 \Delta \phi + \mu^2 \phi = 0$.
- **Exacte oplossingen:** vlakke golven $A\cos(\langle k, x\rangle - \omega t + \delta)$ en uitgaande/inkomende sferische golven $r^{-1} f(r \mp c t)$ op $\mathbb{R}^3 \setminus \{0\}$.
- **Canon Normalization No-Go Theorem (`eq:rad_normalization_invariance_v0832`):** de bronvrije stralingsactie is exact invariant onder $(\mathbf{A}_{\mathrm{eff}}, \rho_{\mathrm{eff}}, K_\gamma) \mapsto (s\mathbf{A}_{\mathrm{eff}}, s^{-2}\rho_{\mathrm{eff}}, s^{-2}K_\gamma)$ voor elke $s > 0$; bronvrije straling legt alleen de verhouding $K_\gamma/\rho_{\mathrm{eff}} = c^2$ vast en **kan de absolute waarde van $\rho_{\mathrm{eff}}$ nooit bepalen**.
- **Material–Link Sector Separation & No-Acoustic-Mode Guard (`eq:material_swirl_tonic_link_guard`):** scheidt $\mathbf{A}_{\mathrm{st}}^{(m)} = \mathbf{v}$ formeel van $\mathbf{A}_{\mathrm{eff}}$ en documenteert dat incompressibele Euler-druk geen longitudinale geluidsgolf ondersteunt.

#### [NEW] `SST/Radiation/DispersionCausalCone.lean` (`SST_T088`)
- Algemene dispersie $\omega(k)$, fase- en groepssnelheid $v_p, v_g = \nabla_k \omega$, met directe vergelijking van (1) luminale straling $\omega = c\|k\|$, (2) IR-torsiedoel $\omega^2 = c^2 k^2(1 + \beta_2 (k r_c)^2)$ (`eq:rt_torsion_ir_dispersion_target` + **`A044` GRB 221009A-falsifier** $\delta(E) = 1 - v_g(E)/c$), en (3) dispersieve Kelvin-buigingsgolven $\omega_K \sim (\Gamma/(4\pi)) k^2 \ln(1/(ka))$ (`eq:rt_kelvin_bending_dispersion_guard`, onbegrensde groepssnelheid voor grote $k$).
- **Eindige voortplantingssnelheid (energie-kegelstelling):** voor $C^2$-oplossingen van $\partial_t^2\phi - c^2\Delta\phi + \mu^2\phi = 0$ daalt de kegelenergie $E_{\mathrm{cone}}(t)$ monotoon ($dE_{\mathrm{cone}}/dt \le 0$), waaruit exacte causale ondersteuning binnen $|x - x_0| \le R - c t$ volgt.

#### [NEW] `SST/Radiation/StressEnergyMomentum.lean` (`SST_T089`)
- Symmetrische energie-impulstensor $T^{\mu\nu}$ voor scalaire/KG-golven: $T^{\mu\nu} = T^{\nu\mu}$, lokale behoudswet $\partial_\mu T^{\mu\nu} = 0$, dominante energievoorwaarde $\|T^{0i}\| \le T^{00}$.
- **Volledige EM-impulsbalans (uitbreiding van `T073`):** Maxwell-spanningstensor $\sigma_{ij}$ en veldimpulsdichtheid $\mathbf{g} = \mathbf{S}/c^2 = \varepsilon_0(\mathbf{E}\times\mathbf{B})$, exact bewijs van $\partial_t g_i - \sum_j \partial_j \sigma_{ij} = -(\rho_q \mathbf{E} + \mathbf{j}\times\mathbf{B})_i$ uit `T073`'s `MaxwellFieldsOn`, doos-impulsbehoud, en stralingsdruk $P_{\mathrm{rad}} = u_{\mathrm{EM}}$ (gericht) en $u_{\mathrm{EM}}/3$ (isotroop via $\mathrm{Tr}\,\sigma = -u_{\mathrm{EM}}$).

#### [NEW] `Integration/T088_RADIATION_WAVE_DISPERSION.md`, `Integration/T089_STRESS_ENERGY_MOMENTUM.md`, `Verification/test_extended_radiation.py`

---

### Story 5 · Geometrische fase (`SST_T090`, `SST_T091`)

**Bouwt voort op:** `T012` (rechthoekige Green/Stokes), `T036`/`T054` (`Tw_0(p,q,b)`), `T047` (normaalframe-rotatie), `T057` (`C_q`), `T075–T076` (`SU(2)`-holonomie & Bloch-bol), Canon `eq:material_swirl_tonic_holonomy` / `eq:canon_gauge_dimension_guard` / `eq:dispersion` / `eq:zeta3_result`, en `A028`/`A030`/`A048`/`A064`/`E012`/`A008`.

#### [NEW] `SST/GeometricPhase/BerryHolonomy.lean` (`SST_T090`)
- Abelse $U(1)$ Berry-connectie $A_j(\lambda) = \mathrm{Im}\,\langle\psi(\lambda)|\partial_j\psi(\lambda)\rangle$, ijktransformatiewet onder $\psi' = e^{i\chi}\psi$, **ijkinvariantie mod $2\pi$ van gesloten-lus holonomie** ($e^{i\gamma'_B} = e^{i\gamma_B}$), Berry-kromming $F_{ij} = \partial_i A_j - \partial_j A_i = 2\,\mathrm{Im}\,\langle\partial_i\psi|\partial_j\psi\rangle$, en rechthoekige Stokes-stelling.
- **Canon Material Swirl–Tonic Holonomy & No-Gauge-Redundancy Guard (`eq:material_swirl_tonic_stokes`, `eq:material_swirl_tonic_holonomy`, `eq:material_swirl_tonic_nogauge`):** $h_C^{(m)} = \Gamma_0^{-1}\oint_C \mathbf{v}\cdot d\boldsymbol{\ell}$, gecombineerd met het formele bewijs dat $\mathbf{v} \mapsto \mathbf{v} + \nabla\chi$ de lokale curl onveranderd laat maar kinetische energie en stroomlijnen wél verandert (materiële snelheid is géén ijkredundante potentiaal!).
- **Canon Gauge-Dimension & Pure-Gauge Maurer–Cartan Guard (`eq:canon_gauge_dimension_guard`):** formeel bewijs dat $\dim[SO(3)^3 / SO(3)_{\mathrm{diag}}] = 6 \neq 12 = \dim(\mathfrak{su}(3)\oplus\mathfrak{su}(2)\oplus\mathfrak{u}(1))$ en dat elke puur-ijk-connectie $\mathcal{W}_\mu = (\partial_\mu O) O^{-1}$ identiek nul-kromming $F_{\mu\nu} = 0$ heeft weg van defecten (Maurer–Cartan-identiteit).

#### [NEW] `SST/GeometricPhase/SpinHalfBerryPhase.lean` (`SST_T090`)
- Expliciete Bloch-bol eigenstate-secties $|\pm(\theta,\phi)\rangle$ van `T076`'s `pauliVec (n̂(θ,φ))`: exacte $A_\phi^\pm(\theta) = \mp\tfrac{1}{2}(1 - \cos\theta)$, $F_{\theta\phi}^\pm = \mp\tfrac{1}{2}\sin\theta$, **exacte ruimtehoekstelling $\gamma_\pm(\theta_0) = \mp\tfrac{1}{2}\Omega_{\mathrm{solid}}(\theta_0)$**, en evenaar-specialisatie $\theta_0 = \pi/2 \implies e^{i\gamma_\pm} = -1$ (directe brug naar `T075`!).

#### [NEW] `SST/GeometricPhase/ToroidalEigenmodes.lean` (`SST_T091`)
- **Bishop-frame paralleltransport & `A030` G2-holonomie-invariantie:** gesloten-lus holonomie-invariantie onder periodieke frame-ijkverschuivingen (`T047`), koppeling van nul-twist Bishop-holonomie op `T(p, q)` aan `T036`/`T054` (`Tw_0(p,q,b) → -q`) en `A008`-zaadgeometrie.
- **Toroïdale eigenmodi & Canon gesloten-drager-dispersie (`eq:dispersion`, `eq:zeta3_result`):** orthonormale Fourier-eigenbasis op $T^2$, Laplace–Beltrami-spectrum $\lambda_{m,n} = (m/R_0)^2 + (n/a)^2$, $C_q$-symmetriesplitsing (`T057`), geometrische-fase-eigenwaardieverschuiving $m \mapsto m + \gamma_B/(2\pi)$, **Canon kubische spectraalsom $\sum_{n\ge 1} \omega_n^{-3}$ met exacte $\zeta(3)$-asymptotiek** (voor $\omega_n^2 = \omega_0^2 + c_\phi^2 (2\pi n/L)^2$, inclusief het Canon-voorbehoud dat $\zeta(3)$ volgt uit elke asymptotisch lineaire modetoren en geen unieke driehoeks-/trefoil-invariant is), plus `E012` complexe deelruimte-overlap.

#### [NEW] `Integration/T090_BERRY_HOLONOMY.md`, `Integration/T091_TOROIDAL_EIGENMODES.md`, `Verification/test_extended_geometric_phase.py`

---

### Story 6 · Kwantummechanica (`SST_T092`, `SST_T093`)

**Bouwt voort op:** `T029` ([MadelungDecomposition.lean](file:///C:/workspace/projects/SST-Lean/SST/FiniteCore/MadelungDecomposition.lean)), `T030–T031`, `T076–T077`, `T082`, `T090`, Canon `sec:appendix_quantum_bridge` (`L7623–7722`) & `subsec:measurement_bridge` (`L5774–5801`) & `sec:delay` (`L6704–6755`), en `A041`/`A042`/`A067`.

#### [NEW] `SST/Quantum/HilbertStatesBornRule.lean` (`SST_T092`)
- Dichtheidsoperatoren (`IsDensityMatrix ρ`), zuiverheid $0 < \mathrm{Tr}(\rho^2) \le 1$ (gelijkheid voor rang-1-projectoren $|\psi\rangle\langle\psi|$), projectieve metingen (PVM `{P_k}`), **Born-meetregel** $p_k = \mathrm{Re}\,\mathrm{Tr}(\rho P_k) \in [0, 1]$, $\sum p_k = 1$, $\langle A\rangle = \mathrm{Tr}(\rho A)$, **Lüders-update** $\rho'_k = p_k^{-1} P_k \rho P_k$ (behoud van `IsDensityMatrix` + herhaalbaarheid), en **algemene Robertson-onzekerheidsrelatie** $\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B) \ge \tfrac{1}{4}|\langle\psi,[A,B]\psi\rangle|^2$ op algemene complexe inproductruimten.

#### [NEW] `SST/Quantum/UnitaryEvolutionEhrenfest.lean` (`SST_T093`)
- Unitaire evolutiegroep $U(t) = \exp(-i t H / \hbar)$ voor Hermitische $H$ en $\hbar > 0$: groepswet, unitariteit, normbehoud, Schrödinger-ODE, Von Neumann-vergelijking, **Schrödinger↔Heisenberg-equivalentie**, en **Ehrenfest-stelling** $d/dt\,\langle A\rangle_t = (i/\hbar)\langle[H, A]\rangle_t$ met energie- en symmetriebehoud ($[H, G] = 0$).
- **Canon `R ↔ T` Meetbrug-snelheidsvergelijking (`eq:rt_phase_rate_equation`, L5793):** $\partial_t P_T = \Gamma_{R\to T} P_R - \Gamma_{T\to R} P_T$ met $P_R + P_T = 1$: exact behoud van totale waarschijnlijkheid, exacte exponentiële relaxatie naar het stationaire evenwicht $P_T^* = \Gamma_{R\to T}/(\Gamma_{R\to T} + \Gamma_{T\to R})$ (met guard dat deze klassieke master-vergelijking decoherentie-boekhouding is en de Born-regel niet afleidt).
- **Canon Vertraagde-Modeselectie (`L6707` / `A067` / `SST-60`):** vastepuntvoorwaarde voor fasevergrendelde discrete modi en lineaire stabiliteitsgrens, gecombineerd met het `A067` Euler-continu-schaling-nuloordeel.

#### [NEW] `SST/Quantum/ClassicalLimitMadelung.lean` (`SST_T093`)
- Directe uitbreiding van `T029` op Canon `eq:madelung_ansatz_appendix`–`eq:quantum_potential_appendix` (inclusief de expliciete **ontologie-scheiding $\rho_\psi \neq \rho_{\mathrm{sub}} \neq \rho_f$** en de **dimensionele $\hbar\,\partial_t\theta$-correctie** op Canon L7669): exacte equivalentie tussen $i\hbar\partial_t\psi = -\frac{\hbar^2}{2m}\Delta\psi + V\psi$ en continuïteit + kwantum-Hamilton–Jacobi met $Q_\hbar = -\frac{\hbar^2}{2m}\frac{\Delta\sqrt{\rho}}{\sqrt{\rho}}$.
- **Klassieke limiet $\hbar \to 0$:** uniforme grens $|Q_\hbar| \le \frac{M}{2 m c_0}\hbar^2 \to 0$ op gladde positieve omhullenden ($\sqrt{\rho} \ge c_0 > 0, |\Delta\sqrt{\rho}| \le M$), plus expliciete `A042`-blind-action & non-derivation guard (lineaire QM, Born-regel en $\hbar$ zijn niet afgeleid uit klassieke Euler-dynamica).

#### [NEW] `Integration/T092_HILBERT_BORN_RULE.md`, `Integration/T093_UNITARY_EVOLUTION_CLASSICAL_LIMIT.md`, `Verification/test_extended_quantum.py`

---

### Story 7 · Verstrengeling (`SST_T094`, `SST_T095`)

**Bouwt voort op:** `T076–T077`, `T088`, `T092`, **`SST-77`** (`SST77_revised_final.tex`), **`SST-76`** (`SST-76_Bell-like_Phase_Witness_for_Swirl-String_Channels.tex`), en Canon `eq:pauli_barrier_regularized`.

#### [NEW] `SST/Entanglement/BipartiteStates.lean` (`SST_T094`)
- Bipartiete Hilbertruimte `Fin d_A × Fin d_B → ℂ`, Kronecker-product `A ⊗ B`, partiële spoor `partialTraceB` (behoud van `IsDensityMatrix`).
- Exact tweequbit-separabiliteitscriterium (`Ψ` factoriseerbaar $\iff \det M_\Psi = 0 \iff \mathrm{Tr}(\rho_A^2) = 1$) en maximale verstrengeling van alle vier Bell-toestanden (`Φ±, Ψ±`, direct gekoppeld aan `T077`'s `spinSinglet` met $\rho_A = \tfrac{1}{2} I_2$).
- **SST-77 Gedeelde-Circulatie Overlap- en Vertragingstriade (`SST-77` §§6–14):**
  - Dimensioneel gesloten schaaltriade $\tau = L / v_*$, $\kappa_{AB} = \omega_c \mathcal{O}_{AB}$, $\ell_\tau = r_c \mathcal{Q}$ met $\tau\omega_c = L/r_c$;
  - Cauchy–Schwarz-begrenzing $|\mathcal{O}_{AB}| \le 1$ voor de $L^2$-snelheidsoverlap (`eq:OAB_def`), exacte schuine-filamentformule $\mathcal{O}_{AB}(\alpha) = (r_c/L)\cot\alpha$ (`eq:OAB_angled`), en vertragingsstabiliteitsgrens $2\kappa_{AB}\tau < \pi/2 \iff \mathcal{O}_{AB}(L/r_c) < \pi/4$ (`eq:stability`).

#### [NEW] `SST/Entanglement/BellCHSH.lean` (`SST_T095`)
- **Maattheoretische LHV Bell–CHSH-ongelijkheid:** voor elke waarschijnlijkheidsruimte $(\Lambda, \mu)$ en meetbare $|A_i|, |B_j| \le 1$ geldt exact $|E(A_0,B_0) + E(A_0,B_1) + E(A_1,B_0) - E(A_1,B_1)| \le 2$.
- **Exacte singlet-correlatie & $2\sqrt{2}$-schending:** $\langle\Psi^-|(\hat{a}\cdot\sigma)\otimes(\hat{b}\cdot\sigma)|\Psi^-\rangle = -\langle\hat{a},\hat{b}\rangle$, met constructieve Bell-hoeken die exact $|S_Q| = 2\sqrt{2} > 2$ opleveren.
- **SST-77 Exacte Triangulaire-vs.-Cosinus-Obstructiestelling (`eq:C_triangle`, `SST-77 §16 Layer 1–2`):**
  - Bewijst dat het SST-77 lokale drempel-uitleesmodel $C_{\mathrm{tri}}(\Delta\theta) = 1 - \frac{2|\Delta\theta|}{\pi}$ voor alle tussenliggende hoeken $|\Delta\theta| \in (0, \pi/2) \cup (\pi/2, \pi)$ strikt verschilt van $\cos(\Delta\theta)$ en aan $|S_{\mathrm{tri}}| \le 2$ voldoet (bewijst wiskundig dat aanpassen van $\mathcal{O}_{AB}$ of $\mathcal{Q}$ in het SST-77-model **nooit** de Bell-grens doorbreekt);
  - **SST-76 Zichtbaarheidsdrempel:** voor $E_{\mathrm{SST}}(\Phi) = -A_{\mathrm{SST}}\cos\Phi$ geldt CHSH-schending $|S| > 2 \iff A_{\mathrm{SST}} > 1/\sqrt{2}$.

#### [NEW] `SST/Entanglement/TsirelsonNoSignalling.lean` (`SST_T095`)
- **Tsirelson-bovengrens (`|S_Q| ≤ 2√2`):** volledig constructief SOS-bewijs voor dichotome commuterende Hermitische observabelen ($A_i^2 = B_j^2 = I, [A_i, B_j] = 0$):
  $$2\sqrt{2}\,I \mp \mathcal{B} = \frac{1}{\sqrt{2}}\left(\frac{A_0 + A_1}{\sqrt{2}} \mp B_0\right)^2 + \frac{1}{\sqrt{2}}\left(\frac{A_0 - A_1}{\sqrt{2}} \mp B_1\right)^2 \ge 0.$$
- **Kwantum No-Signalling-stelling:** voor elke bipartiete $\rho_{AB}$ en elke twee lokale POVM's bij Bob is Alice' marginale kansverdeling $\sum_b \mathrm{Tr}(\rho_{AB}(M_a^x \otimes M_b^y)) = \mathrm{Tr}_A(\rho_A M_a^x)$ strikt onafhankelijk van Bob's instelling $y$.
- **SST-77 Vier-Laags Bell/CHSH-Kloofcontract** (Layer 1 correlatievorm, Layer 2 CHSH, Layer 3 Born-regel, Layer 4 no-signalling) + Canon `eq:pauli_barrier_regularized`-scheiding (hydrodynamische overlap-straf ≠ fermionische verstrengeling).

#### [NEW] `Integration/T094_BIPARTITE_ENTANGLEMENT.md`, `Integration/T095_BELL_TSIRELSON_NOSIGNALLING.md`, `Verification/test_extended_entanglement.py`

---

### Story 8 · Deeltjesfamilies (`SST_T096`, `SST_T097`)

**Bouwt voort op:** `T054–T057`, `T066–T067`, `T070–T071`, `T078`, `T080`, `T087`, [RubanCinquefoilTubularCertificate.lean](file:///C:/workspace/projects/SST-Lean/Verification/RubanCinquefoilTubularCertificate.lean), Canon `subsec:framed_selflinking_spinorial` (`L2952–3133`), `subsec:integration_knotmap` (`L6235–6262`), `sec:appendix_explicit_mass` (`L7518–7622`), `SST-88`, `SST-90`, en `A043`/`A055`/`A057`/`A059`/`A087`/`E010–E013`.

#### [NEW] `SST/Particles/TorusKnotClassification.lean` (`SST_T096`)
- Discrete knoopclassificatie `TorusKnotType` (`p, q > 0`, `Nat.Coprime p q`, chiraliteit `±`), kruisingsgetal $c(p,q) = \min(p(q-1), q(p-1))$, vlechtindex $b(p,q) = \min(p,q)$ en Seifert-genus $g(p,q) = \frac{1}{2}(p-1)(q-1)$.
- **Exacte Alexander-polynomen $\Delta_{p,q}(t) \in \mathbb{Z}[t]$:** bewezen polynoomidentiteit $(t^p - 1)(t^q - 1)\Delta_{p,q}(t) = (t^{pq} - 1)(t - 1)$, graad $2 g(p,q)$, symmetrie $\Delta_{p,q} = \Delta_{q,p}$, knoopdeterminant $|\Delta_{p,q}(-1)|$, en paarsgewijze topologische ongelijkheid van onknoop, `T(2,3)` ($\det = 3$), `T(2,5)` ($\det = 5$), `T(2,7)` ($\det = 7$) en `T(3,4)` ($\det = 1$, graad $6$).
- **Canon Spinorial $\mathbb{Z}_2$ Lepton-Ladder Theorem (`eq:SL_torus_pq`, `eq:E_chi`, `eq:SL_phys_pq1`, L2952–3133):** voor de windingsenergie $E(\chi) = E_0 + \frac{2\pi^2 A_\parallel}{L}\chi^2$ ($A_\parallel, L > 0$):
  1. In de scalaire/periodieke $U(1)$-klasse ($\chi \in \mathbb{Z}$) ligt het unieke globale minimum bij $\chi_{\mathrm{ground}} = 0 \implies SL_{\mathrm{phys}} = pq$ (bosonisch, even voor $T(2,q)$);
  2. In de spinoriële/anti-periodieke $\theta = \pi$-klasse ($\chi \in 2\mathbb{Z} + 1$) liggen de gedegenereerde minima bij $\chi_{\mathrm{ground}} = \pm 1 \implies SL_{\mathrm{phys}}(T(2,q)) = 2q \pm 1$ (`3_1 → 5/7`, `T(2,5) → 9/11`, `T(2,7) → 13/15`), volledig onafhankelijk van $(A_\parallel, L) > 0$, met de Canon-falsifier $Q_H(T(2,5)) \neq 11$ en het expliciete voorbehoud dat $\theta = \pi$ een superselectie-invoer is.

#### [NEW] `SST/Particles/MassSpectrumRatios.lean` (`SST_T097`)
- **Canon Transparency Guard (`eq:pure_geometric_mass_baseline`, `eq:M0_me_quarter_reduction`, L7535–7544):** exact algebraïsch bewijs dat substitie van $\rho_{\mathrm{horn}} = m_e c^2/(2\pi v_*^2 r_c^3)$ en $r_c/\lambda_c = \alpha/(4\pi)$ de basisformule $M_0(T) = 2\pi^3\rho_{\mathrm{horn}}(r_c^5/\lambda_c^2)\mathcal{L}_{\mathrm{tot}}(T)$ exact reduceert tot $M_0(T) = \frac{m_e}{4}\mathcal{L}_{\mathrm{tot}}(T)$ (alle $\alpha$-factoren vallen weg; voor de trefoil geeft $\mathcal{L}_{3_1} \approx 16.37$ dus $M_0(3_1) \approx 4.09 m_e \neq m_e$ — formele anti-circulariteitsguard!).
- **Explicit Invariant Kernel (`eq:explicit_kernel`) & `SST-90` Master-Equation Factorisatie:** schaalvrije massaverhoudingen $M(K_1)/M(K_2)$ (invariant onder `T066`/`T067`/`T070` Euler-herschaling `(s, λ)`), Koide-algebra $Q(m_1, m_2, m_3) \in [1/3, 1)$, en **lepton-hiërarchie-falsifiers (`T080`)** die bewijzen dat naïeve lineaire/kwadratische schaling in $c(T(2, 2k+1))$ (`3:5:7` of `9:25:49`) wiskundig gefalsifieerd wordt door $m_\mu/m_e \approx 206.768$, $m_\tau/m_e \approx 3477.23$.

#### [NEW] `SST/Particles/TopologicalChargeAssignment.lean` (`SST_T097`)
- Formele randwindings-ladingshomomorfismen $q_\partial : \mathrm{OrientedKnotSector} \to \mathbb{Q}$ (`tab:particle_candidate_mapping`, L6242): exacte $C$-pariteitsinversie $q_\partial(\overline{K}) = -q_\partial(K)$ (`T050`/`T071`), additiviteit onder samenstelling $q_\partial(K_1 \sqcup K_2) = q_\partial(K_1) + q_\partial(K_2)$, neutraliteit van deeltje–antideeltje-paren, consistente gehele lepton- (`0, ±1`) en fractionele $\tfrac{1}{3}\mathbb{Z}$ drie-strengs/kleur-sectoren (triple-gear proton vs. Borromean neutron), **plus de Canon-guard dat elektrische lading $\neq$ ruwe Hopf-heliciteit / paarsgewijze linking** en het bewijs van niet-uniciteit van topologische ladingstoewijzing zonder dynamische koppeling (`T071–T074`, `A059`).

#### [NEW] `Integration/T096_TORUS_KNOT_CLASSIFICATION.md`, `Integration/T097_PARTICLE_MASS_CHARGE_SPECTRUM.md`, `Verification/test_extended_particles.py`

---

### Gedeelde integratiebestanden (bijgewerkt na elke Story)

- [MODIFY] [SST.lean](file:///C:/workspace/projects/SST-Lean/SST.lean)
- [MODIFY] [THEOREM_REGISTRY.json](file:///C:/workspace/projects/SST-Lean/THEOREM_REGISTRY.json)
- [MODIFY] [PublicTheoremExclusions.json](file:///C:/workspace/projects/SST-Lean/Verification/PublicTheoremExclusions.json) *(alleen indien Lean gegenereerde hulplemma's toevoegt)*
- [MODIFY] [ROADMAP.md](file:///C:/workspace/projects/SST-Lean/ROADMAP.md), [ARCHITECTURE.md](file:///C:/workspace/projects/SST-Lean/ARCHITECTURE.md) en [VALIDATION.md](file:///C:/workspace/projects/SST-Lean/VALIDATION.md)

---

## Verificatieplan

### Geautomatiseerde verificatie (verplicht na élke Story)

1. **Lean-modulebouw (`-DwarningAsError=true`):**
   ```powershell
   lake build SST.<Domein>.<Module>
   lake env lean -DwarningAsError=true SST/<Domein>/<Module>.lean
   ```
2. **Volledige certificeringspijplijn `G0–G6`:**
   ```powershell
   $env:LEAN_NUM_THREADS="4"
   python -B Verification/certify.py --report .lake/certification/extended-storyXX-windows/CERTIFICATE.json --evidence-dir .lake/certification/extended-storyXX-windows
   ```
   Verifieert `G0` (schema v3, unieke ID's, geverifieerde `CANON_MAPPING.json`-ankers op SHA-256 + regelnummer, `empirical_status = "NOT_RUN"`), `G1` (constanteninventaris), `G2` (`leanchecker SST --verbose`), `G3/G4` (`AxiomAudit.lean`: uitsluitend `{propext, Classical.choice, Quot.sound}`, 100% omgekeerde declaratie-dekking), `G5` (alle 5 bestaande afhankelijkheidsaudits `PASS`), en `G6` (`BoundarySmoke.lean` + volledige Python-regressiesuite inclusief de nieuwe `Verification/test_extended_*.py`).
3. **Onafhankelijke FP64 Python-crosscheck per Story (toegevoegd aan `G6`):**
   - Story 1: symplectische puntvortex-integrator + action–phase mass-shell fixed-`P` vs. fixed-`V` residu;
   - Story 2: PPN lichtafbuiging & Shapiro-kwadratuur (`γ_PPN ∈ {0, 1}`), Cassini-gate, Bernoulli–Swirl-Clock locking `δ n_γ = -δ p / (ρ_F c²)`;
   - Story 3: `SST-73` no-monopole-quadratuur (`Q_0 ≈ 0`, `Q_k ≈ 0`, `r⁻³`-verval) vs. `ρ_m`-Poisson `1/r`, Eötvös `η(K_A, K_B)` en `G_swirl`/`tan² φ_G = 1`;
   - Story 4: `L_rad` schaalinvariantie, 3D golf-/Maxwell-spanningstensor-residu, GRB `δ(E)` vs. Kelvin-dispersie;
   - Story 5: Bloch-bol Wilson-lus vs. `∓Ω/2`, Bishop-holonomie-ijkinvariantie (`A030` G2), `ζ(3)`-spectraalsom;
   - Story 6: matrix-exponentiële `U(t)`, Born/Lüders/Robertson, `R ↔ T` relaxatie, Madelung `Q_ħ = O(ħ²)` en `ħ ∂_t θ`-dimensiecheck;
   - Story 7: `SST-77` triangulaire correlatie (`S_tri ≤ 2`) vs. singlet `2√2`, Tsirelson SOS-eigenwaarden, no-signalling-marginalen, `SST-76` `A > 1/√2`;
   - Story 8: Alexander-polynomen & determinanten `T(2,3)..T(3,4)`, spinoriële `2q ± 1`-ladder, `M_0 = (m_e/4) L_tot`, Koide/lepton-hiërarchie-falsifiers.
4. **Planhygiëne (HARD GATE):** na elke geslaagde Story eerst frontmatter + checkboxes + Trace in het Story-plan en Epic-plan bijwerken en het Story-plan met `✅` hernoemen vóórdat de volgende Story start.

### Handmatige / externe verificatie (blijft expliciet `NOT_RUN`)

- `G7` (onafhankelijke review), `G8` (SST-Workbench CPU/GPU-pariteit, incl. `A004_EulerGen` FP64-pariteitsvereiste) en `G9` (empirische validatie) blijven expliciet als `NOT_RUN` gelogd; `RELEASE_QUALIFIED` blijft `false`.
