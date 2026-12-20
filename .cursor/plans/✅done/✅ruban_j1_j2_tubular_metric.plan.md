---
name: Ruban J1/J2 tubular metric
overview: Exact Cartesian and polar pullback metrics for the certified Ruban trefoil chart.
todos:
  - id: baseline
    content: Verify T061 parent checkpoint and preserve existing local changes
    status: completed
  - id: frame
    content: Identify the actual twisted-chart differential in the rotated frame
    status: completed
  - id: metric
    content: Verify the Cartesian and polar Gram matrices, determinants and axis behavior
    status: completed
  - id: evidence
    content: Register T036 endpoints and verify the source-bound G0–G6 checkpoint
    status: completed
---

# Ruban J1/J2 tubular metric

- [x] Verify the T061 source checkpoint and pinned dependencies. Preserve existing dirty sources.
- [x] Reuse the existing Ruban and coordinate-rotation derivatives. Identify the angular-to-arclength normalization and the equal-arclength phase connection.
- [x] Derive both actual pullback matrices. Verify determinant and positive-definiteness conditions, and distinguish the Cartesian and polar axis limits.
- [x] Run the pinned build and source-bound certification, and record the T036 registry delta and checkpoint.

## Trace

Owner approved the bounded first tranche from the repository-aware review plan. Parent: `.lake/rc10-checkpoints/t061-vorticity-realization`. Work targets `SST/FiniteCore/RubanTubularMetric.lean`. Scope is local trefoil geometry. The wider J3–J8 research tasks retain their own review boundaries.

Focused Lean compilation passed with `warningAsError`. The actual frame differential, physical arclength connection, metric matrices, determinant, definiteness and both axis endpoints are registered under T036. Full replay is recorded at the verification gate.

Final verification: Linux G0–G6 PASS on 114 modules and 167 Python regressions. Windows build, axiom/registry checks and four focused Lean examples PASS. Research checkpoint `.lake/rc10-checkpoints/ruban-j1-j2-metric`. Certificate SHA-256 `23826db300a4174517d26519376afbd341019d0c36b032dda406ba2f19f4a715`.
