"""CPU Gauss-linking diagnostic for smooth phase and width changes on T(3,5)."""

from __future__ import annotations

import json
import math
import platform

import numpy as np

from rc63_twist_meridian_sl_numerical import gauss_link


P, Q, R0, B = 3, 5, 1.0, 0.22
ORDERS = (512, 1024)
CASES = ((0, 0.0, 0.065), (0, 0.4, 0.085), (1, 0.0, 0.065), (1, 0.4, 0.085),
         (-2, 0.0, 0.065), (-2, 0.4, 0.085))
REFINEMENT_TOLERANCE = 0.12
FINE_TOLERANCE = 0.02


def ribbon(grid: np.ndarray, winding: int, modulation: float, width: float):
    cosine, sine = np.cos(P * grid), np.sin(P * grid)
    radial = np.column_stack((cosine, sine, np.zeros_like(grid)))
    azimuth = np.column_stack((-sine, cosine, np.zeros_like(grid)))
    axis = np.array([0.0, 0.0, 1.0])
    cos_meridian, sin_meridian = np.cos(Q * grid), np.sin(Q * grid)
    radius = R0 * (1 + B * cos_meridian)
    radius_rate = -R0 * B * Q * sin_meridian
    radius_acceleration = -R0 * B * Q**2 * cos_meridian
    centerline = radius[:, None] * radial + (R0 * B * sin_meridian)[:, None] * axis
    velocity = (radius_rate[:, None] * radial + (P * radius)[:, None] * azimuth
                + (R0 * B * Q * cos_meridian)[:, None] * axis)
    acceleration = ((radius_acceleration - P**2 * radius)[:, None] * radial
                    + (2 * P * radius_rate)[:, None] * azimuth + (Q * radius_rate)[:, None] * axis)
    speed = np.linalg.norm(velocity, axis=1)[:, None]
    tangent = velocity / speed
    tangent_rate = (acceleration - tangent * np.sum(tangent * acceleration, axis=1)[:, None]) / speed
    normal = cos_meridian[:, None] * radial + sin_meridian[:, None] * axis
    normal_rate = ((-Q * sin_meridian)[:, None] * radial + (P * cos_meridian)[:, None] * azimuth
                   + (Q * cos_meridian)[:, None] * axis)
    binormal = np.cross(tangent, normal)
    binormal_rate = np.cross(tangent_rate, normal) + np.cross(tangent, normal_rate)
    phase = winding * grid + modulation * np.sin(grid)
    phase_rate = (winding + modulation * np.cos(grid))[:, None]
    a, d = np.cos(phase)[:, None], np.sin(phase)[:, None]
    rotated = a * normal + d * binormal
    rotated_rate = a * normal_rate + d * binormal_rate + phase_rate * (-d * normal + a * binormal)
    return centerline, velocity, centerline + width * rotated, velocity + width * rotated_rate


def main() -> int:
    results = []
    for winding, modulation, width in CASES:
        estimates = [gauss_link(*ribbon(np.arange(n) * (2 * math.pi / n), winding, modulation, width))
                     for n in ORDERS]
        candidate = winding - P * Q
        results.append({"winding": winding, "phase_modulation": modulation, "width": width,
                        "estimates": estimates, "candidate_integer": candidate,
                        "fine_error": abs(estimates[-1] - candidate),
                        "refinement_difference": abs(estimates[-1] - estimates[-2])})
    phase_width_differences = [abs(results[i]["estimates"][-1] - results[i + 1]["estimates"][-1])
                               for i in range(0, len(results), 2)]
    passed = (all(row["fine_error"] <= FINE_TOLERANCE and
                  row["refinement_difference"] <= REFINEMENT_TOLERANCE for row in results)
              and max(phase_width_differences) <= FINE_TOLERANCE)
    print(json.dumps({
        "status": "PASS" if passed else "FAIL", "backend": "CPU binary64",
        "p": P, "q": Q, "R0": R0, "b": B, "orders": ORDERS, "cases": results,
        "numpy": np.__version__, "python": platform.python_version(),
        "fine_tolerance": FINE_TOLERANCE, "refinement_tolerance": REFINEMENT_TOLERANCE,
        "fine_phase_width_differences": phase_width_differences,
        "cpp": "NOT_RUN", "intel_arc": "NOT_RUN", "cuda": "NOT_RUN",
    }, indent=2, allow_nan=False))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
