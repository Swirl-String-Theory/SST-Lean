---
name: S02 Uyar normal-tube injectivity certificates
overview: Produce separate Lean and Python geometric normal-tube injectivity certificates for Ruban trefoil T(2,3) and cinquefoil T(2,5) (local curvature + far-arc separation + overlap rejection + Uyar non-promotion boundary).
todos:
  - id: contract-and-lean
    content: Write UyarRopelengthContract.md and prove T(2,5) Federer reach, separate T(2,3)/T(2,5) certificates, overlap rejection, and Uyar non-promotion in RubanCinquefoilTubularCertificate.lean
    status: completed
  - id: python-certifier
    content: Implement ruban_tube_injectivity_certifier.py, generate separate trefoil and cinquefoil JSON certificates, and write G6 unit tests
    status: completed
  - id: verify-and-certify
    content: Run Lean build, axiom audit, certifier runs, Python tests, VALIDATION.md update, and G0-G6 certification
    status: completed
isProject: true
---

# Story 02 · Uyar — Afzonderlijke normaalbuis-certificaten voor Ruban-trefoil en -cinquefoil

[Epic](✅epic.plan.md) · [Ali Uyar, A linear upper bound for ropelength](https://www.aliuyar.dev/math/diao-linear-ropelength/)

PDF SHA-256: `2606dccc60214cff7fa8c6260e88abc906ac6a986291a84625c537870c201951`.

## Scope en epistemische grens

- Uyar's Lean 4.37.0-bewijs is niet onafhankelijk herbouwd (`UYAR_REBUILD = NOT_RUN`).
- Maakt afzonderlijke geometrische normaalbuis-certificaten voor de Ruban-trefoil `T(2,3)` en Ruban-cinquefoil `T(2,5)`: controleert voor elke seed zowel lokale injectiviteit ($\kappa_{\max} a < 1$, $J_{\min} > 0$) als niet-lokale injectiviteit tussen ver uit elkaar gelegen boogsegmenten.
- Een aangetoonde overlap verwerpt die seed als ingebedde vortexbuis (inclusief exacte overlap-getuigen boven $b = 77/500 = 0.154$, zoals A047 baseline $\sigma = 0.42$).
- De algemene existentiebovengrens $\mathrm{Rop}(K) \le C\,\mathrm{cr}(K)$ certificeert geen specifieke Ruban-seed, energieminimum of twistsector.

## Werk en acceptatie

- [x] Schrijf [Verification/UyarRopelengthContract.md](../../../../Verification/UyarRopelengthContract.md).
- [x] Formaliseer en verifieer [Verification/RubanCinquefoilTubularCertificate.lean](../../../../Verification/RubanCinquefoilTubularCertificate.lean) (globale Federer-reach `HasReachAtLeast` voor `T(2,5)` bij $b = 77/500$, afzonderlijke `T(2,3)`- en `T(2,5)`-certificaten, overlap-verwerpingsstelling + concrete $a > b$- en $\sigma = 0.42$-verwerpingen, en Uyar non-promotiebewijs).
- [x] Bouw [Verification/ruban_tube_injectivity_certifier.py](../../../../Verification/ruban_tube_injectivity_certifier.py) en genereer twee afzonderlijke certificaten: `Integration/RubanTrefoilTubeCertificate.json` en `Integration/RubanCinquefoilTubeCertificate.json` (incl. `T(2,3)` fixture + `T(2,5)` analytisch + read-only `A003-v0.1.1` `5_1` indien aanwezig).
- [x] Bouw G6-regressietests [Verification/test_ruban_tube_injectivity.py](../../../../Verification/test_ruban_tube_injectivity.py).
- [x] Draai `lake env lean -DwarningAsError=true Verification/RubanCinquefoilTubularCertificate.lean`, `#print axioms`, `unittest`, certifier-run en volledige `Verification/certify.py` G0–G6, en werk `VALIDATION.md` bij.

## Trace

- Lean build (`-DwarningAsError=true`): PASS, 0 warnings, 0 `sorry`; `#print axioms` schoon (`{propext, Classical.choice, Quot.sound}`).
- Contract LF SHA-256: `dd5039f90b5d1c0515b4b98887687dc15c107c9c184b568c6556ce1758fccef4`.
- Lean module LF SHA-256: `da34a76e63c426ac9982f9d43c757f67bff9bd95c5a70127c3a7378246cbe21b`.
- Certifier LF SHA-256: `95699026a173ed71c9a5f1159e9efdd333c167159b0701bff4e2b4909ae8e835`.
- Tests LF SHA-256: `262932eb28d45992af5f7c0a5bc9d7101977719a29fbeae840e3ec42809b7a4d` (4/4 PASS).
- Afzonderlijke certificaten:
  - [Integration/RubanTrefoilTubeCertificate.json](../../../../Integration/RubanTrefoilTubeCertificate.json) (LF SHA-256 `fba9c4c5f3141242bd5c830853e71be4cf833b4fe99985c22c5801e9afef4aee`)
  - [Integration/RubanCinquefoilTubeCertificate.json](../../../../Integration/RubanCinquefoilTubeCertificate.json) (LF SHA-256 `cc6d9da6d3c31b25d93ad6a99b0619e0790042ec08b0ace8d03210f782eda4a6`)
- Certificering G0–G6: PASS (`186/186` Python tests, `135` kernel modules, `2226` declarations) → `.lake/certification/dec2026-story02-uyar-windows/CERTIFICATE.json`. `UYAR_REBUILD` en G7–G9 `NOT_RUN`.
- `VALIDATION.md` bijgewerkt.
