# Ring benchmark · independent reference and thin-interface cross-check

The [original gate](FRAENKEL_NORBURY_RING_VOLUME_AUDIT.md) is frozen as `INCONCLUSIVE`. This follow-up evaluates the two requirements still open for the constant-profile thin ring. Its verdict is review evidence for the existing Euler epic.

## Criteria recorded before this rerun

- Keep all six fitted carriers, source parameters, positive controls and negative controls from the [volume evidence](FraenkelNorburyRingVolume_Evidence.json). Verify its source hashes. Require the original five passing ring cases and both sets of controls to pass.
- For the thin constant ring at α = 0.10, keep the same volume window, stencil, collar, two outer boxes and acceptance limits. Evaluate the nested spacings 0.01, 0.005 and 0.0025 in the base box and repeat 0.0025 in the expanded box. Use the existing evaluator's refinement and truncation checks on that ladder.
- Compare the existing, independently fitted normalized speeds of the constant rings at α = 0.10 and 0.20 with [Protas' W.dat](https://arxiv.org/src/1810.06068v2/anc/W.dat), using the existing absolute tolerance 0.005. This contour solution implements the same midpoint and cross-sectional area normalizations. Require the exact table hash `bb0e2cadaf1057805e04f8a8465ca26e57907afc92fb3c5d5161018c5c403403`. The α = 0.35 historical reference bracket remains unchanged. [Protas, §2](https://arxiv.org/abs/1810.06068)
- Require all original prequalification checks other than the two superseded reference lookups. Report the two lookup results side by side. Keep the superseded historical disagreement and the original gate visible in the evidence.

This follow-up checks a resolution and reference choice motivated by already observed sensitivity. Its successful result would support an updated numerical calibration protocol. The planned Lean witnesses and the Euler pressure criterion for a concrete Ruban carrier are separate work.
