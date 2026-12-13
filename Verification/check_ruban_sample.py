"""Verify the frozen Ruban fixture and compare vertices with the A008 curve."""

import argparse
import hashlib
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def compare():
    pin = json.loads((ROOT / "Integration/RubanT023GeometryCertificate.json").read_bytes())["seed"]
    path = ROOT / pin["path_bundled"]
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != pin["expected_sha256"]:
        raise ValueError("Ruban bundled fixture SHA-256 mismatch")
    vertices = [tuple(map(float, line.split())) for line in data.decode().splitlines()
                if line.strip() and not line.startswith("#")]
    if len(vertices) != pin["n_points"]:
        raise ValueError("Wrong number of Ruban vertices")
    amplitude = 77 / 500
    old_azimuth, unwrapped = 0.0, 0.0
    angles, errors = [], []
    for x, y, z in vertices:
        azimuth = math.atan2(y, x)
        unwrapped += math.remainder(azimuth - old_azimuth, math.tau)
        old_azimuth = azimuth
        theta = unwrapped / 2
        radial = 1 + amplitude * math.cos(3 * theta)
        predicted = (radial * math.cos(2 * theta), radial * math.sin(2 * theta),
                     amplitude * math.sin(3 * theta))
        angles.append(theta)
        errors.append(math.dist((x, y, z), predicted))
    gaps = [b - a for a, b in zip(angles, angles[1:] + [angles[0] + math.tau])]
    max_error = max(errors)
    tolerance = 1e-10
    return {
        "status": "PASS" if min(gaps) > 0 and max_error <= tolerance else "FAIL",
        "scientific_status": "REFERENCE_NOT_PROMOTED", "sha256": digest, "vertices": len(vertices),
        "amplitude": amplitude, "scale": 1, "min_angular_gap": min(gaps),
        "max_angular_gap": max(gaps), "max_vertex_error": max_error, "tolerance": tolerance,
        "method": "unwrap planar azimuth and divide by toroidal winding; compare Cartesian coordinates",
        "scope": "binary64 vertex correspondence diagnostic; no certified embedding, reach or Hausdorff bound",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    result = compare()
    args.report.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
