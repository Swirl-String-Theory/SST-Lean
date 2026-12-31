"""Re-evaluate the unresolved thin-ring checks without editing the original gate."""

import argparse
import json
from pathlib import Path

import numpy as np

from ring_volume_verification import (
    BASE, EXPANDED, PREQUAL, ROOT, FrozenRing, MeridionalBox, assess, evaluate_volume, sha,
)


ORIGINAL = ROOT / "Integration/FraenkelNorburyRingVolume_Evidence.json"
CONTRACT = ROOT / "Integration/FRAENKEL_NORBURY_RING_REFERENCE_CROSSCHECK.md"
VOLUME_VERIFIER = Path(__file__).with_name("ring_volume_verification.py").resolve()
REFERENCE_URL = "https://arxiv.org/src/1810.06068v2/anc/W.dat"
REFERENCE_HASH = "bb0e2cadaf1057805e04f8a8465ca26e57907afc92fb3c5d5161018c5c403403"


def crosscheck(reference):
    if sha(reference) != REFERENCE_HASH:
        raise ValueError("The input must be the pinned Protas W.dat")
    speeds = dict(np.loadtxt(reference))
    volume = json.loads(ORIGINAL.read_bytes())
    if any(sha(ROOT / path) != digest for path, digest in volume["sources_sha256"].items()):
        raise ValueError("The original evidence source hashes no longer match")
    prequal = json.loads(PREQUAL.read_bytes())
    cases = {(c["alpha"], c["profile"]): c for c in prequal["cases"]}
    old_volume = {(c["alpha"], c["profile"]): c for c in volume["cases"]}
    expected = {(a, p) for a in (0.10, 0.20, 0.35) for p in ("constant", "smooth")}
    if set(cases) != expected or set(old_volume) != expected:
        raise ValueError("Expected the six frozen profile/radius cases")
    references = {}
    prequal_ok = True
    for (alpha, profile), case in cases.items():
        checks = dict(case["checks"])
        if profile == "constant" and alpha in (0.10, 0.20):
            estimate = case["grids"][-1]["norbury_speed"]
            reference_speed = float(speeds[alpha])
            error = abs(estimate - reference_speed)
            passed = error <= prequal["screen_tolerances"]["reference_speed"]
            references[str(alpha)] = {"estimate": estimate, "protas": reference_speed, "absolute_error": error,
                                      "historical_reference_passed": checks["reference_speed"], "passed": passed}
            checks["reference_speed"] = passed
        prequal_ok = prequal_ok and all(checks.values())
    thin_key = (0.10, "constant")
    model = FrozenRing(thin_key[0], cases[thin_key]["grids"][-1], False)
    base = [evaluate_volume(MeridionalBox(BASE, h), model, 0.2) for h in (0.01, 0.005, 0.0025)]
    expanded = evaluate_volume(MeridionalBox(EXPANDED, 0.0025), model, 0.2)
    thin = assess(base, expanded)
    checks = {"six_prequalification_cases": prequal_ok, "thin_volume_and_interface": thin["status"] == "PASS",
              "other_five_volume_cases": all(old_volume[key]["status"] == "PASS" for key in expected - {thin_key}),
              "positive_controls": volume["gate_checks"]["positive_controls"],
              "negative_controls": volume["gate_checks"]["negative_controls"]}
    return {
        "crosscheck_status": "PASS" if all(checks.values()) else "INCONCLUSIVE",
        "original_ring_benchmark_gate": volume["ring_benchmark_gate"],
        "checks": checks, "protas_reference": {"url": REFERENCE_URL, "sha256": REFERENCE_HASH, "cases": references},
        "thin_constant_profile": thin,
        "source_sha256": {p.relative_to(ROOT).as_posix(): sha(p) for p in (
            ORIGINAL, PREQUAL, CONTRACT, VOLUME_VERIFIER, Path(__file__).resolve())},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.write_text(json.dumps(crosscheck(args.reference), indent=2, allow_nan=False) + "\n", encoding="utf-8")
