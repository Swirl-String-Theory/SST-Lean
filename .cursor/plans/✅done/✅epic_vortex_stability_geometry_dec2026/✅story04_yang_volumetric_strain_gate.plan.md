---
name: S04 Yang volumetric maximum-strain resolution gate
overview: Sharpen T065 relative-energy stability to the symmetric strain tensor in Lean, prove bounded vorticity does not bound strain, and build a low-memory volumetric Ruban strain resolution gate in Python.
todos:
  - id: contract-and-lean
    content: Write YangStrainResolutionContract.md and prove T065 symmetric-strain sharpening, Yang origin counterexample, Riccati bound, and resolution-gate theorems in StrainResolutionGate.lean
    status: completed
  - id: python-strain-gate
    content: Implement low-memory slab-wise volumetric strain monitor and Ruban 3-grid resolution gate in volumetric_strain_gate.py plus G6 unit tests
    status: completed
  - id: verify-and-certify
    content: Run Lean build, axiom audit, volumetric Ruban gate run, Python tests, VALIDATION.md update, and G0-G6 certification
    status: completed
isProject: true
---

# Story 04 · Yang — Volumetrische maximale-rek resolutiegate & `T065` verscherping

[Epic](✅epic.plan.md) · [Cheng Yang, arXiv:2612.32830v1](https://arxiv.org/abs/2612.32830)

PDF SHA-256: `07915cdead9308af9254098e2cad234d35c405bd0650007f8a6d4ec83cc5d038`.

## Scope en epistemische grens

- Yang's voorbeeld is axisymmetrisch zonder swirl, $U_0 \in B^{5/4}_{12,1} \cap L^2$, continu en glad buiten de oorsprong (geen blow-up voor overal gladde begindata).
- Controleert bij een volumetrische Ruban-run ook de maximale symmetrische rek $\|(\nabla u + \nabla u^\top)/2\|_\infty$, niet alleen piekvorticiteit $\|\omega\|_\infty$.
- Als die rek bij roosterverfijning niet convergeert, blijft de kernstabiliteit strikt onbeslist (`UNDECIDED_UNCONVERGED_STRAIN`). Dat is een resolutiecontrole, geen bewijs voor een singulariteit in de trefoil.

## Werk en acceptatie

- [x] Schrijf [Verification/YangStrainResolutionContract.md](../../../../Verification/YangStrainResolutionContract.md).
- [x] Formaliseer en verifieer [Verification/StrainResolutionGate.lean](../../../../Verification/StrainResolutionGate.lean) (symmetrische/scheve decompositie op `EulerSpace3`, verscherping van `T065` `relativeEnergy_le_exp` naar symmetrische reknorm, Yang-oorsprongmatrix `diag(λ, λ, -2λ)` met nul vorticiteit en reknorm $2|\lambda|$, Riccati-vergelijking en formele resolutiegate + niet-singulariteitsclausule).
- [x] Bouw [Verification/volumetric_strain_gate.py](../../../../Verification/volumetric_strain_gate.py) (slab-gewijze exacte $3\times 3$ symmetrische eigenwaarden op A047-compatibel half-spectrum rFFT-rooster, Taylor–Green- en nul-vorticiteitscontroles, en volumetrische Ruban `T(2,3)` 3-roosterladder) en schrijf `Integration/VolumetricRubanStrainGate_Evidence.json`.
- [x] Bouw G6-regressietests [Verification/test_volumetric_strain_gate.py](../../../../Verification/test_volumetric_strain_gate.py).
- [x] Draai `lake env lean -DwarningAsError=true Verification/StrainResolutionGate.lean`, `#print axioms`, `unittest`, volumetrische run en volledige `Verification/certify.py` G0–G6, en werk `VALIDATION.md` bij.

## Trace

- Lean build (`-DwarningAsError=true`): PASS, 0 warnings, 0 `sorry`; `#print axioms` schoon (`unconvergedStrain_yields_undecided` / `unconvergedStrain_not_singularity_proof` uses `∅`, overige 21 hoofdtheorema's `{propext, Classical.choice, Quot.sound}`).
- Contract LF SHA-256: `c796346a56d6fb257188b7bca0067028fe1867bdf18bde73c1a47fc24dc418ad`.
- Lean module LF SHA-256: `6a832a6e61739dae0c749f13e9d26d2a2972cddfb9b1057e6eea6fe304cce262`.
- Gate runner LF SHA-256: `be037a1c85845611c1490f0e592b7765ec6c0c0f623913c5dca7a7dcac64d069`.
- Tests LF SHA-256: `66bc40d99498f7f724115a48662ac120036d8a6ef701a5e39b46dca5ec0c42c8` (5/5 PASS).
- Evidence JSON: [Integration/VolumetricRubanStrainGate_Evidence.json](../../../../Integration/VolumetricRubanStrainGate_Evidence.json) (LF SHA-256 `cf6b313cb7a02b163527a5ad1925a5fdda49de6431f1eebdfb2ac3e19df7a290`, `strain_resolution_gate_qualification=PASS`, 6/6 checks PASS).
- Certificering G0–G6: PASS (`196/196` Python tests in `17.845s`, `135` kernel modules, `2226` declarations) → `.lake/certification/dec2026-story04-yang-windows/CERTIFICATE.json`. G7–G9 `NOT_RUN`.
- `VALIDATION.md` bijgewerkt.
