---
name: S02 C_q multi-harmonic free-boundary tubes for T(2,3) (m=0,3,6), T(2,5), and T(3,4)
overview: Generalize FreeBoundaryCorrection.lean to t-dependent multi-harmonic area-preserving cross-section tubes with Lean-verified injectivity, Piola divergence-free vorticity, and SL invariance; certify T(3,4) tubular geometry; and run a C_q-symmetric free-boundary solver across T(2,3) (m=0,3,6), T(2,5), and T(3,4) with reach guarding and interior Lamb residual diagnostics.
todos:
  - id: lean-general-tube
    content: Implement and verify Verification/GeneralFreeBoundaryTube.lean (t-dependent cross-section diffeomorphism, injectivity, Piola div=0, SL invariance, azimuthal Fourier mode decomposition)
    status: pending
  - id: t34-tube-cert
    content: Extend tubular injectivity certifier to T(3,4) and generate Integration/TorusT34TubeCertificate.json before optimization
    status: pending
  - id: free-boundary-solver
    content: Implement Verification/free_boundary_trefoil_solver.py and Verification/test_free_boundary_trefoil.py across T(2,3) (m=0,3,6), T(2,5), and T(3,4) and generate Integration/FreeBoundaryTrefoil_Evidence.json
    status: pending
  - id: verify-certify-commit
    content: Run Lean build, leanchecker, axiom audit, unittest, full G0-G6 certify.py, update VALIDATION.md, check off/rename plan, and commit Story 02
    status: pending
isProject: true
---

# Story 02 · $C_q$-symmetrische $t$-afhankelijke vrije-rand-buizen (`T(2,3)` `m = 0, 3, 6`, `T(2,5)` en `T(3,4)`)

[Epic](epic.plan.md) · Vereist Story 01 (`RING_BENCHMARK_GATE = PASS`)

## Scope en epistemische grens

- Generaliseert `Verification/FreeBoundaryCorrection.lean` van constante quadrupool naar algemene $t$-afhankelijke multi-harmonische dwarsdoorsnede-diffeomorfismen $\Psi_t$ op een gedeformeerde $C_q$-symmetrische knoop-centerline $C(t)$ met het gladde compact gedragen `expNegInvGlue`-kernprofiel.
- Dekt vijf geknoopte kandidaten (alle binnen hun cyclische $C_q$-symmetriesector en bewaakt tegen zelf-overlap via Uyar/Federer-reach):
  1. `T(2,3)` native (`m = 0`, `SL = -6`, `C_3`),
  2. `T(2,3)` energie-verlagende sector (`m = 3`, `SL = -3`, `C_3`),
  3. `T(2,3)` nul-linking controle (`m = 6`, `SL = 0`, `C_3`),
  4. `T(2,5)` cinquefoil (`m = 0`, `SL = -10`, `C_5`, reach $\ge 1/20$, `aStar = 1/40`),
  5. `T(3,4)` torusknoop (`m = 0`, `SL = -12`, `C_4`, even $q = 4$, `aStar = 1/50`, met voorafgaand eigen normaalbuis-injectiviteitscertificaat).
- **Epistemische grens:** Verdwijnende rand-normaalflux ($R_\Sigma \to 0$) elimineert de P1-randobstructie maar is strikt **noodzakelijk en niet voldoende** voor een globaal `T064` Euler-evenwicht; het interieur-Lamb-residu $R_{\mathrm{Lamb}}$ wordt daarom expliciet gemeten op elk geoptimaliseerd profiel en vormt de directe overdracht naar Story 03.

## Werk en acceptatie

- [ ] Formaliseer en verifieer `Verification/GeneralFreeBoundaryTube.lean`:
  - Algemene $2\pi$-periodieke, gladde, oppervlaktebehoudende dwarsdoorsnede-kaart $\Psi_t$ (compositie van $t$-afhankelijke quadrupool met hogere azimutale harmonischen $n = 3, 4$).
  - Globale injectiviteit (`generalPerturbedTube_injective`) en strikt positieve Jacobiaan (`generalPerturbedTube_jacobian_ne_zero`) onder uniforme reach-grens $\sup_{t, q} \|\Psi_t(q)\| < a_{\mathrm{reach}}$.
  - Exacte parameter-divergentievrijheid van de Piola-pushforward bij $t$-afhankelijke $\Psi_t$ en windingssector $m$ (`generalPerturbedPiola_div_eq_zero`), plus topologische linking-invariantie (`SL = m - pq`) onder injectieve isotopie.
  - Azimutale Fourier-obstructiedecompositie ($n = 1$ dipool $\leftrightarrow (C(t), d, \Omega)$, $n = 2$ quadrupool $\leftrightarrow$ P1 antipodale normaalrek, $n \ge 3$ hogere harmonischen) en noodzakelijk-maar-onvoldoende-grens tegenover `VariationalEulerBridge.bodyPressure_iff_lamb_is_gradient`.
- [ ] Certificeer de normaalbuis-injectiviteit en far-arc-scheiding van `T(3,4)` (`b = 77/500`, `aStar = 1/50`) met `Verification/ruban_tube_injectivity_certifier.py` en schrijf `Integration/TorusT34TubeCertificate.json` (verifieer ook expliciet de harde overlap-verwerping boven de reach-grens).
- [ ] Bouw `Verification/free_boundary_trefoil_solver.py` (gevectoriseerde Piola Biot–Savart + gedempte `scipy.optimize.least_squares` over $(U_z, \Omega_z, C(t), \Psi_t)$ binnen harde reach-bewaking $r_{\max} < 0.9\,\mathrm{reach}(C)$, 3-resolutieladder, evaluatie van $R_\Sigma$, $R_\Sigma^{\max}$ én interieur-$R_{\mathrm{Lamb}}$ voor alle 5 geknoopte kandidaten) en schrijf `Integration/FreeBoundaryTrefoil_Evidence.json`.
- [ ] Bouw snelle G6-regressietests in `Verification/test_free_boundary_trefoil.py`.
- [ ] Verifieer: `lake env lean -DwarningAsError=true Verification/GeneralFreeBoundaryTube.lean`, `leanchecker`, `#print axioms`, `unittest`, volledige `Verification/certify.py` (`G0–G6 PASS`), nul diff in `SST/`/`SST.lean`/`THEOREM_REGISTRY.json`/`Releases/`, werk `VALIDATION.md` bij, vink dit plan en `epic.plan.md` af, hernoem naar `✅story02_free_boundary_tube_solver.plan.md` en maak lokale commit.

## Trace

- Nog niet gestart.
