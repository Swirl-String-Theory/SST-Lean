"""Numerical T023 circle check using Cartesian chord and tangent samples."""

import argparse
import json
import math
from pathlib import Path


def exact(a):
    root = math.sqrt(4 - a * a)
    return (math.log((2 + root) / a) - root) / (4 * math.pi)


def chord(u):
    return math.hypot(math.cos(u) - 1, math.sin(u))


def quadrature(a, panels):
    if not 0 < a < 2 or panels < 2 or panels % 2:
        raise ValueError("Require 0 < cutoff < 2 and a positive even Simpson panel count")
    # Locate the strict chord mask's single crossing on the half-circle.
    lo, hi = 0.0, math.pi
    for _ in range(60):
        middle = (lo + hi) / 2
        if chord(middle) > a:
            hi = middle
        else:
            lo = middle
    step = (math.pi - hi) / panels
    def integrand(u):
        # Tangents are (0,1) and (-sin(u),cos(u)). Use the one-sided value
        # at the lower quadrature endpoint, which does not affect the integral.
        return math.cos(u) / chord(u)
    values = (integrand(hi + i * step) * (4 if i % 2 else 2) for i in range(1, panels))
    integral = step / 3 * math.fsum((integrand(hi), integrand(math.pi), math.fsum(values)))
    return integral / (4 * math.pi)


def comparison():
    cases = []
    for cutoff in (0.03, 0.1, 0.5, 1.0, 1.5, 1.95):
        panels = 16384
        coarse = quadrature(cutoff, panels // 2)
        fine = quadrature(cutoff, panels)
        reference = exact(cutoff)
        cases.append({
            "cutoff": cutoff, "panels": panels, "coarse": coarse, "fine": fine,
            "closed_form": reference, "refinement_delta": abs(fine - coarse),
            "absolute_error": abs(fine - reference), "tolerance": 2e-9,
            "pass": abs(fine - reference) <= 2e-9,
        })
    return {"method": "composite Simpson with Cartesian chord-mask bisection", "cases": cases,
            "status": "PASS" if all(case["pass"] for case in cases) else "FAIL"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    result = comparison()
    args.report.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
