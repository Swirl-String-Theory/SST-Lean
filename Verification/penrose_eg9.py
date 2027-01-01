"""Assess the current EG9 evidence and replay independent exact boundary controls."""

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from itg_multitarget_audit import TARGETS, audit_multi, run


ROOT = Path(__file__).resolve().parents[1]
ANCHORS = {
    "independent_scale": ("066", "067", "068"),
    "carrier_spin_and_exchange": ("075", "076", "077"),
    "dynamics_and_field_law": ("068", "073", "083", "088", "089"),
    "preparation_and_readout": ("092", "094", "095"),
    "operational_metrology": ("084", "085"),
    "joint_carrier_and_blind_prediction": ("079", "080", "097"),
}
BRIDGE_TARGETS = {
    **TARGETS,
    "action": {"reduced_planck_constant", "hbar"},
    "spin_sector": {"electron_spin", "electron_spin_label", "electron_doubled_spin"},
}


def boundary_controls():
    # Positive T066 similarity with prescribed constant density. Compare the
    # scales themselves, not fitted values of an action or circulation quantum.
    length, speed, density = map(Fraction, (2, 3, 5))
    s, circulation_factor = map(Fraction, (2, 3))
    rescaled_length = s * length
    rescaled_speed = circulation_factor / s * speed
    old_action = density * speed * length**4
    new_action = density * rescaled_speed * rescaled_length**4
    assert new_action / old_action == circulation_factor * s**3 == 24
    assert rescaled_length * rescaled_speed / (length * speed) == circulation_factor

    # Same lapse, independently chosen spatial responses. Radar is defined
    # from the clock, while the independent rod is held fixed.
    lapse = Fraction(1, 2)
    possible_speeds = [lapse / rod_scale for rod_scale in (1, lapse)]
    assert possible_speeds == [Fraction(1, 2), 1]
    flight_duration = 2 * Fraction(1, 2) / 2
    radar_length = flight_duration / 2
    assert 2 * radar_length / flight_duration == 1
    assert 2 / flight_duration == 4

    # A crossing in a projection leaves the height at the crossing unknown.
    crossing, lifted = (0, 0, 0), (0, 0, 1)
    assert crossing[:2] == lifted[:2] and crossing != lifted

    # A two-outcome instrument that retains the measured bit has deterministic
    # repeats conditional on the first readout.
    initial = {0: Fraction(1, 2), 1: Fraction(1, 2)}
    repeat = {(a, b): initial[a] * int(a == b) for a in initial for b in initial}
    assert sum(repeat.values()) == 1
    assert [sum(repeat[a, b] for b in initial) for a in initial] == list(initial.values())
    assert repeat[1, 1] == Fraction(1, 2) != initial[1] ** 2

    return {
        "similarity_action_ratio": str(new_action / old_action),
        "same_lapse_coordinate_speeds": list(map(str, possible_speeds)),
        "radar_and_independent_rod_speeds": ["1", "4"],
        "projected_crossing_heights": [0, 1],
        "updated_and_iid_plus_plus_weights": ["1/2", "1/4"],
    }


def assess(root):
    registry_bytes = (root / "THEOREM_REGISTRY.json").read_bytes()
    registry = {row["id"][-3:]: row for row in json.loads(registry_bytes)["theorems"]}
    anchors = {}
    keys = ("id", "formal_proof_status", "physical_applicability", "provenance_independence",
            "empirical_status", "unresolved_obligations")
    for requirement, ids in ANCHORS.items():
        anchors[requirement] = [{key: registry[i][key] for key in keys} for i in ids]

    routes = run(root)["graphs"]
    candidates = {}
    for graph_name, result in routes.items():
        graph_path = root / "Integration" / graph_name
        contract = json.loads(graph_path.with_name(graph_name.replace("Dependencies", "RouteContract")).read_bytes())
        canonical_id, candidate_id = contract["canonical_route"], contract["candidate_route"]
        primary = result["original_rc7_audit"]
        multi = audit_multi(json.loads(graph_path.read_bytes()), targets=BRIDGE_TARGETS,
                            required_inputs=contract["required_inputs"])
        candidates[graph_name] = {
            "source_sha256": result["source_sha256"],
            "contract_sha256": result["contract_sha256"],
            "primary_target": contract["target"],
            "canonical_route": canonical_id,
            "candidate_route": candidate_id,
            "canonical": primary[canonical_id],
            "candidate": primary[candidate_id],
            "canonical_target_diagnostic": multi[canonical_id],
            "candidate_target_diagnostic": multi[candidate_id],
        }

    unresolved = [requirement for requirement, rows in anchors.items()
                  if any(row["provenance_independence"] == "UNRESOLVED" for row in rows)]
    unresolved_routes = [name for name, result in candidates.items()
                         if result["candidate"]["status"] == "UNRESOLVED"]
    target_dependent_routes = [name for name, result in candidates.items()
                               if result["candidate"]["status"] == "TARGET_DEPENDENT"]
    return {
        "gate": "EG9",
        "status": "BLOCKED" if unresolved or unresolved_routes or target_dependent_routes else "REVIEW_REQUIRED",
        "registry_sha256": hashlib.sha256(registry_bytes).hexdigest(),
        "unresolved_requirement_groups": unresolved,
        "unresolved_independent_routes": unresolved_routes,
        "target_dependent_candidate_routes": target_dependent_routes,
        "registered_joint_empirical_status": registry["080"]["empirical_status"],
        "mathematical_controls": boundary_controls(),
        "registry_anchors": anchors,
        "route_audits": candidates,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    report = assess(ROOT)
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"EG9 {report['status']}: {len(report['unresolved_requirement_groups'])} unresolved requirement groups, "
          f"{len(report['unresolved_independent_routes'])} unresolved independent routes, "
          f"joint empirical validation {report['registered_joint_empirical_status']}")
    print(f"PASS {len(report['mathematical_controls'])} exact controls and {len(report['route_audits'])} route audits")


if __name__ == "__main__":
    main()
