"""Trace every declared path from a reconstruction to its calibration target."""

import argparse
import json
from pathlib import Path


DEFAULT_GRAPH = Path(__file__).resolve().parents[2] / "Integration/ElectronMassDependencies.json"
DEFAULT_CONTRACT = DEFAULT_GRAPH.with_name("ElectronMassRouteContract.json")


def audit(graph, contract=None):
    nodes = graph["nodes"]
    target = graph["target"]
    routes = graph["routes"]
    if nodes[target]["kind"] != "external":
        raise ValueError(f"Calibration target must be an external input: {target}")
    if not isinstance(routes, list) or not routes or any(
        nodes[route]["kind"] != "derived" for route in routes
    ):
        raise ValueError("Expected a nonempty list of derived route IDs")
    if len(routes) != len(set(routes)):
        raise ValueError("Duplicate route IDs")

    for name, node in nodes.items():
        kind, inputs = node["kind"], node["inputs"]
        if not isinstance(inputs, list) or not all(isinstance(item, str) for item in inputs):
            raise ValueError(f"Expected a list of input IDs at {name}")
        if len(inputs) != len(set(inputs)):
            raise ValueError(f"Duplicate input IDs at {name}")
        if kind not in {"derived", "external", "unresolved"} or bool(inputs) != (kind == "derived"):
            raise ValueError(f"Invalid provenance kind or input list at {name}")
        missing = set(inputs) - nodes.keys()
        if missing:
            raise ValueError(f"Unknown inputs at {name}: {', '.join(sorted(missing))}")

    if contract is not None:
        if contract["schema_version"] != 1 or target != contract["target"] or set(routes) != {
            contract["canonical_route"], contract["candidate_route"]
        }:
            raise ValueError("Dependency graph target or routes differ from the route contract")
        for name, required in contract["required_inputs"].items():
            if name not in nodes:
                raise ValueError(f"Missing route contract node {name}")
            missing = set(required) - set(nodes[name]["inputs"])
            if missing:
                raise ValueError(f"Omitted required dependency at {name}: {', '.join(sorted(missing))}")

    def trace(name, path, target_paths, unresolved):
        if name in path:
            raise ValueError(f"Cycle in declared inputs: {' -> '.join((*path, name))}")
        path = (*path, name)
        if name == target:
            target_paths.append(path)
        elif nodes[name]["kind"] == "unresolved":
            unresolved.add(name)
        for dependency in nodes[name]["inputs"]:
            trace(dependency, path, target_paths, unresolved)

    results = {}
    for route in routes:
        target_paths, unresolved = [], set()
        trace(route, (), target_paths, unresolved)
        status = "NO_DECLARED_TARGET_PATH"
        if target_paths:
            status = "TARGET_DEPENDENT"
        elif unresolved:
            status = "UNRESOLVED"
        results[route] = {
            "status": status,
            "target_paths": target_paths,
            "unresolved_inputs": sorted(unresolved),
        }
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", nargs="?", type=Path, default=DEFAULT_GRAPH)
    parser.add_argument(
        "--contract",
        type=Path,
        default=None,
        help="Route contract JSON (defaults to sibling *RouteContract.json of the graph)",
    )
    args = parser.parse_args()
    try:
        graph = json.loads(args.graph.read_text(encoding="utf-8"))
        contract_path = args.contract
        if contract_path is None:
            name = args.graph.name
            if name.endswith("Dependencies.json"):
                contract_path = args.graph.with_name(
                    name.replace("Dependencies.json", "RouteContract.json")
                )
            else:
                contract_path = DEFAULT_CONTRACT
        contract = json.loads(Path(contract_path).read_text(encoding="utf-8"))
        print(json.dumps(audit(graph, contract), indent=2))
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.exit(2, f"Dependency audit failed: {error}\n")


if __name__ == "__main__":
    main()
