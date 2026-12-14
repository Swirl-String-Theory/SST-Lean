"""Independent periodic trapezoidal Gauss quadrature for the A008 ribbon."""

import json

import numpy as np


def ruban_curve(amplitude, theta):
    """Return the unit-major-radius curve and its angular derivative."""
    cos_2, sin_2 = np.cos(2 * theta), np.sin(2 * theta)
    cos_3, sin_3 = np.cos(3 * theta), np.sin(3 * theta)
    radius = 1 + amplitude * cos_3
    radius_prime = -3 * amplitude * sin_3
    position = np.column_stack((radius * cos_2, radius * sin_2, amplitude * sin_3))
    tangent = np.column_stack((radius_prime * cos_2 - 2 * radius * sin_2,
                               radius_prime * sin_2 + 2 * radius * cos_2, 3 * amplitude * cos_3))
    return position, tangent


def gauss_integral(amplitude, width, sample_count):
    angles = np.arange(sample_count) * (2 * np.pi / sample_count)
    inner, inner_tangent = ruban_curve(amplitude, angles)
    outer, outer_tangent = ruban_curve(amplitude + width, angles)
    total = 0.0
    for start in range(0, sample_count, 64):
        block = slice(start, start + 64)
        delta = inner[block, None] - outer[None, :]
        cross = np.cross(inner_tangent[block, None], outer_tangent[None, :])
        numerator = np.einsum("ijk,ijk->ij", delta, cross)
        distance_sq = np.einsum("ijk,ijk->ij", delta, delta)
        total += float(np.sum(numerator / distance_sq**1.5))
    return total * (2 * np.pi / sample_count)**2 / (4 * np.pi)


def main():
    amplitude = 0.154
    cases = [(width, 1024) for width in (0.01, 0.05, 0.20, 0.80)]
    cases.extend([(0.01, 2048), (0.01, 4096)])
    print(json.dumps({
        "scope": "binary64 quadrature of the Gauss kernel, with no numerical error certificate",
        "B0": amplitude,
        "samples_per_edge": [
            {"width_over_R0": width, "N": n, "gauss_integral": gauss_integral(amplitude, width, n)}
            for width, n in cases
        ],
    }, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
