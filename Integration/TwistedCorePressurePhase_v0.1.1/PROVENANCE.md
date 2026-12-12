# Provenance

Original v0.1.0 inputs and historical BEM files: `inputs/source_ledger.json` contains exact archive names, members and SHA-256. `legacy_runner.py` is the earlier run.py unchanged; `legacy_compare_backends.py` has only import-path adaptation. Original v0.1.0 outputs preserved under `historical/v010_outputs`. Original Gilbert `ideal.txt` SHA 66404ee9356501a2441a29c399c36269f83172107f3b405ce802c4d5963b1dbf. Ruban SHA 127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89 is REQUIRED for original promotion; mirror-only reference otherwise.

Drive sources retrieved as raw original Python files from B007 Gate1/Gate2 and B001. `vendor/SOURCES.json` records actual Drive IDs and SHA-256; `g1_seed.py` is a byte-identical alias of the Gate1 constructor for historical imports (not represented as the independently fetched Gate2 g1_seed). Gate2 `gate2.py` is archived for comparison, not executed directly; new residual uses six rigid directions, second-order finite differences and a support halo. B001 actual sector quadrature and oscillator averaging are invoked; GP strain/grid definitions are reused, while the independent longitudinal-gradient model is new. Historical `model_assumptions.json` copied verbatim, not runtime input. Contains NaN from original export; do not treat as a qualified JSON certificate.

Primary sources:
- B007 Gate1 README: https://docs.google.com/document/d/1wkT1cD_7CxGahV-3ifLLrzIcbzuqTGal/edit
- B007 Gate2 README: https://docs.google.com/document/d/1AyV5Y3SIerPeHMTsZlZhebw3GqiypGcv/edit
- B001 sector volume: https://docs.google.com/document/d/1Yh9p4Q4G_vEYBAV7qM2vQLJQ3Kw4j_ZI/edit
- B001 phase-pressure: https://docs.google.com/document/d/1eLxISbUTK1LheYkN2rfaHspeGTEyQ5AR/edit
- B001 major revision: https://docs.google.com/document/d/1zLvcytxnXbsBHFzw12jSqJIcCz0WncIY/edit
- B004 v18 five-knot production: https://docs.google.com/document/d/1x0q5TQT6p_di1BEty1KXC1InggcwrXrO/edit (b=3 selected, b=2 only subleading diagnostic).

The q ladder, grid sizes, small spline radius, regularization floors and GP k/strain values are new explicitly chosen diagnostic parameters, not SST Canon values and not selected from observed alpha. Geometry SHA cannot establish physical independence of historical choices. No files on Drive or GitHub modified.
