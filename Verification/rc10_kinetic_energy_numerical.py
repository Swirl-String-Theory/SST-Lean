"""CPU smoke for RC10 S1 on an uncalibrated RC8 (2,3) field.

For solenoidal compact vorticity the whole-space kinetic energy is the
Coulomb double integral of omega(x)·omega(y)/(8*pi*|x-y|). This runner
estimates that integral on two staggered tube grids without a cutoff.
Its refinement check concerns this discretization and is not an error bound.
"""

from __future__ import annotations

from dataclasses import replace
import json
import math
import platform

import numpy as np

from rc8_story10_numerical import Field, SPAN, disk_grid


ORDERS = ((36, 4, 8), (60, 5, 10), (84, 6, 12))
FINAL_REFINEMENT_LIMIT = 0.06
SCALING_RELATIVE_TOLERANCE = 2e-12


def weighted_current(field: Field, order: tuple[int, int, int], stagger: bool):
    nodes, weights = disk_grid(field, *order)
    if stagger:
        nodes[:, 0] += SPAN / (2 * order[0])
        cosine = math.cos(SPAN / (2 * order[2]))
        sine = math.sin(SPAN / (2 * order[2]))
        nodes[:, 1:] = nodes[:, 1:] @ np.array([[cosine, sine], [-sine, cosine]])
    positions, current = field.source(nodes)
    return positions, weights[:, None] * current


def energy(field: Field, order: tuple[int, int, int]) -> float:
    left, left_current = weighted_current(field, order, False)
    right, right_current = weighted_current(field, order, True)
    subtotal = []
    for start in range(0, len(left), 32):
        end = start + 32
        delta = left[start:end, None, :] - right[None, :, :]
        distance = np.sqrt(np.einsum("ijk,ijk->ij", delta, delta))
        if np.any(distance == 0):
            raise ValueError("The staggered grids hit the Coulomb diagonal")
        products = np.einsum("ik,jk->ij", left_current[start:end], right_current)
        subtotal.append(float(np.sum(products / distance)))
    return math.fsum(subtotal) / (8 * math.pi)


def main() -> int:
    field = Field(R0=1.0, b=0.154, a=0.065, mode="native", m=0, gamma=1.0)
    energies = [energy(field, order) for order in ORDERS]
    refinement = abs(energies[-1] / energies[-2] - 1)
    amplitude = -1.5
    spatial = 1.5
    scaled = replace(field, R0=spatial * field.R0, a=spatial * field.a)
    cases = (
        ("signed_amplitude", replace(field, gamma=amplitude), amplitude**2),
        ("fixed_circulation_homothety", scaled, spatial),
        ("fixed_vorticity_amplitude_homothety", replace(scaled, gamma=spatial**2), spatial**5),
    )
    values = {}
    for name, specimen, factor in cases:
        observed = energy(specimen, ORDERS[1])
        expected = factor * energies[1]
        values[name] = {"observed": observed, "expected": expected,
                        "relative_error": abs(observed / expected - 1)}
    zero = energy(replace(field, gamma=0.0), ORDERS[0])
    passed = (all(math.isfinite(value) and value > 0 for value in energies)
              and refinement <= FINAL_REFINEMENT_LIMIT and zero == 0
              and all(case["relative_error"] <= SCALING_RELATIVE_TOLERANCE
                      for case in values.values()))
    print(json.dumps({
        "status": "PASS" if passed else "FAIL", "backend": "CPU binary64",
        "python": platform.python_version(), "numpy": np.__version__,
        "geometry": vars(field), "orders": ORDERS, "energy_estimates": energies,
        "final_refinement_relative_difference": refinement,
        "final_refinement_limit": FINAL_REFINEMENT_LIMIT,
        "scaling_relative_tolerance": SCALING_RELATIVE_TOLERANCE,
        "scalings": values, "zero_circulation_energy": zero,
        "cpp": "NOT_RUN", "intel_arc": "NOT_RUN", "cuda": "NOT_RUN",
    }, indent=2, allow_nan=False))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
