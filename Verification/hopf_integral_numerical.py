"""Independent quadrature for the oriented Hopf parameter square and its excision."""

import argparse
from functools import lru_cache
import json
from pathlib import Path
import sys

import numpy as np


TAU = 2 * np.pi
RADII = (0.1, 0.05, 0.01, 0.001)
OUTER = (-0.75, 0.25, -0.25, 0.75)


def chart(u, v):
    """The difference vector and its two tangents in pole-centered coordinates."""
    u, v = np.broadcast_arrays(u, v)
    su, cu = np.sin(TAU * u), np.cos(TAU * u)
    sv, cv = np.sin(TAU * v), np.cos(TAU * v)
    zero = np.zeros_like(u)
    difference = np.stack((1 - cv - cu, -su, -sv), axis=-1)
    ds = TAU * np.stack((su, -cu, zero), axis=-1)
    dt = TAU * np.stack((sv, zero, -cv), axis=-1)
    return difference, ds, dt


def dot(u, v):
    return np.sum(u * v, axis=-1)


def jacobian(u, v):
    difference, ds, dt = chart(u, v)
    return dot(difference, np.cross(ds, dt)) / np.linalg.norm(difference, axis=-1) ** 3


def angular_numerator(position, direction):
    return position[..., 1] * direction[..., 2] - position[..., 2] * direction[..., 1]


def primitive(u, v, angular=False):
    difference, ds, dt = chart(u, v)
    length = np.linalg.norm(difference, axis=-1)[..., None]
    sphere = difference / length
    dy = (ds - sphere * dot(sphere, ds)[..., None]) / length
    dz = (dt - sphere * dot(sphere, dt)[..., None]) / length
    denominator = np.sum(sphere[..., 1:] ** 2, axis=-1) if angular else 1 + sphere[..., 0]
    return angular_numerator(sphere, dy) / denominator, angular_numerator(sphere, dz) / denominator


@lru_cache(maxsize=2)
def gauss_rule(order):
    return np.polynomial.legendre.leggauss(order)


def interval_rule(lo, hi, order):
    nodes, weights = gauss_rule(order)
    half_length = (hi - lo) / 2
    return (hi + lo) / 2 + half_length * nodes, half_length * weights


def integrate_rectangle(function, bounds, order=96):
    a, b, c, d = bounds
    u, wu = interval_rule(a, b, order)
    v, wv = interval_rule(c, d, order)
    return float(wu @ function(u[:, None], v[None, :]) @ wv)


def boundary_sides(bounds, angular=False, order=96):
    a, b, c, d = bounds
    u, wu = interval_rule(a, b, order)
    v, wv = interval_rule(c, d, order)
    return tuple(map(float, (
        wu @ primitive(u, c, angular)[0],
        wv @ primitive(b, v, angular)[1],
        -wu @ primitive(u, d, angular)[0],
        -wv @ primitive(a, v, angular)[1],
    )))


def run():
    cases = []
    for radius in RADII:
        box = (-radius, radius, -radius, radius)
        edge_integrals = boundary_sides(box)
        cases.append({
            "epsilon": radius,
            "oriented_sides": edge_integrals,
            "inner_boundary": sum(edge_integrals),
            "angular_sides": boundary_sides(box, angular=True),
            "excluded_integral": integrate_rectangle(jacobian, box),
            "excluded_integral_bound": 16 * np.pi**2 * radius**2,
        })
    return {
        "scope": "binary64 numerical regression",
        "limit": 4 * np.pi,
        "outer_boundary": sum(boundary_sides(OUTER)),
        "jacobian_integral": integrate_rectangle(jacobian, OUTER),
        "orientation_reversed_jacobian_integral": integrate_rectangle(
            lambda u, v: -jacobian(-0.5 - u, v), OUTER
        ),
        "cases": cases,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    report = json.dumps(run(), allow_nan=False, indent=2) + "\n"
    if args.out:
        args.out.write_text(report, encoding="utf-8")
    else:
        sys.stdout.write(report)


if __name__ == "__main__":
    main()
