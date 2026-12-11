# T035 remainder-bound research specification

Status: **OPEN** — Phase A (v0.2.1) records the absolute T023 envelope and packages `|R'|` hypotheses; it does **not** construct a hard-cutoff Biot–Savart derivative.

## Ruban absolute envelope (insufficient for precision radius)

Pinned discrete Ruban estimates (`Integration/RubanT023GeometryCertificate.json`, SHA `127de915…`):

| Quantity | Value |
|---|---:|
| `L` | ≈ 12.90101 |
| `K_discrete` | ≈ 1.09808 |
| `h` | ≈ 0.45079 |
| `d` | ≈ 0.30800 |
| `errorBound` | ≈ 28.97040 |
| `δ = errorBound/(4π)` | ≈ **2.30539** |
| T034 shift `2√(δ/π)` | ≈ **1.713** |
| Target-free root `1/(2π)` | ≈ **0.159** |

Conclusion: the absolute envelope alone cannot close a precision radius claim near `1/(2π)` via T034.

## Research directions (not implemented here)

1. **Oscillation tightening.** Bound `ω ≥ R(y₀) − R(y)` on a narrow admissible window around `y₀` rather than a uniform `|R| ≤ δ` on the full T023 cutoff regime.
2. **Named smoothed cutoff.** Replace the hard chord cutoff by an explicitly documented mollified kernel; prove `HasDerivAt` in the radius and a uniform `|R'| ≤ ε` on an open interval containing `1/(2π)`.
3. **Free-boundary analysis.** Restrict stationarity to radii bounded away from the moving cutoff surface `2a = h` and control the one-sided derivative.
4. **Pullback wiring.** Map physical cutoff radius `a` to dimensionless `y = a v / |Γ|` before feeding BS remainders into T024/T034 (see `physicalRadius_of_dimensionless`).

## Non-goals

- No claim that Ruban or Gilbert predicts α.
- No hard-cutoff `|R'|` theorem in v0.2.1.
- No promotion of `N_RT` or Electron Closure.
