"""Replay the RC7 route audits and trace eight targets as an ITG diagnostic."""

import argparse
import hashlib
import json
from pathlib import Path

from DependencyAudit.audit import audit


# These are explicit diagnostic names. For example, a calibrated radius or
# circulation is reached through its declared edges, never an alias for alpha.
TARGETS = {
    "alpha": {"fine_structure_constant", "alpha", "alpha_inverse"},
    "mass": {"measured_electron_mass", "electron_mass", "m_e"},
    "charge": {"measured_electron_charge", "elementary_charge", "electron_charge"},
    "g": {"electron_g_factor", "measured_electron_g_factor", "g_e"},
    "anomaly": {"electron_anomaly", "measured_electron_anomaly", "a_e"},
    "bohr_radius": {"bohr_radius", "measured_bohr_radius", "a_0"},
    "classical_radius": {"classical_electron_radius", "r_e"},
    "compton": {"electron_compton_wavelength", "electron_reduced_compton_wavelength"},
}
RC7_GRAPH_STEMS = (
    "ElectronMass",
    "FineStructure",
    "IndependentFineStructure",
    "RouteBAlpha",
    "TwistedCorePressurePhase",
)


def _validate_graph(graph, required_inputs):
    nodes, routes = graph["nodes"], graph["routes"]
    if not isinstance(routes, list) or not routes or any(
        not isinstance(route, str) or route not in nodes or nodes[route]["kind"] != "derived"
        for route in routes
    ) or len(routes) != len(set(routes)):
        raise ValueError("Expected distinct derived route IDs")

    def checked_inputs(name, field, inputs):
        if not isinstance(inputs, list) or any(not isinstance(node, str) for node in inputs):
            raise ValueError(f"Expected a list of IDs at {name}.{field}")
        if len(inputs) != len(set(inputs)):
            raise ValueError(f"Duplicate IDs at {name}.{field}")
        missing = set(inputs) - nodes.keys()
        if missing:
            raise ValueError(f"Unknown IDs at {name}.{field}: {', '.join(sorted(missing))}")
        return inputs

    edges = {}
    for name, node in nodes.items():
        inputs = checked_inputs(name, "inputs", node["inputs"])
        selection = checked_inputs(name, "selection_inputs", node.get("selection_inputs", []))
        kind = node["kind"]
        if kind not in {"derived", "external", "unresolved"} or bool(inputs) != (kind == "derived"):
            raise ValueError(f"Invalid provenance kind or input list at {name}")
        for flag in ("retrospective_target_exposure", "provenance_verified"):
            if flag in node and type(node[flag]) is not bool:
                raise ValueError(f"Expected a boolean at {name}.{flag}")
        edges[name] = tuple(dict.fromkeys(inputs + selection))

    for name, required in (required_inputs or {}).items():
        if name not in nodes:
            raise ValueError(f"Missing route contract node {name}")
        missing = set(required) - set(nodes[name]["inputs"])
        if missing:
            raise ValueError(f"Omitted required input at {name}: {', '.join(sorted(missing))}")

    # Check every node, including parts of the graph outside the current routes.
    checked = set()

    def check_cycle(name, path):
        if name in path:
            raise ValueError(f"Cycle in declared inputs: {' -> '.join((*path, name))}")
        if name in checked:
            return
        for dependency in edges[name]:
            check_cycle(dependency, (*path, name))
        checked.add(name)

    for name in nodes:
        check_cycle(name, ())
    return edges


def audit_multi(graph, targets=TARGETS, required_inputs=None):
    """Report declared paths and missing provenance without certifying independence."""
    nodes = graph["nodes"]
    edges = _validate_graph(graph, required_inputs)

    def paths_from(name, ancestors=()):
        path = (*ancestors, name)
        yield path
        for dependency in edges[name]:
            yield from paths_from(dependency, path)

    results = {}
    for route in graph["routes"]:
        paths = list(paths_from(route))
        reached = {path[-1] for path in paths}
        unresolved = sorted(name for name in reached if nodes[name]["kind"] == "unresolved")
        exposed = sorted(name for name in reached if nodes[name].get("retrospective_target_exposure"))
        unverified = sorted(
            name for name in reached
            if nodes[name]["kind"] == "external" and not nodes[name].get("provenance_verified")
        )
        selection_paths = [
            list(path) for path in paths
            if len(path) > 1 and path[-1] in nodes[path[-2]].get("selection_inputs", [])
        ]
        results[route] = {}
        for target, aliases in targets.items():
            hits = [list(path) for path in paths if path[-1] in aliases]
            declared = sorted(nodes.keys() & aliases)
            if hits:
                status = "TARGET_DEPENDENT"
            elif unresolved or exposed or unverified or not declared:
                status = "UNRESOLVED"
            else:
                status = "NO_DECLARED_TARGET_PATH"
            results[route][target] = {
                "status": status,
                "target_paths": hits,
                "target_nodes_in_graph": declared,
                "selection_paths": selection_paths,
                "unresolved_inputs": unresolved,
                "retrospective_exposure_nodes": exposed,
                "unverified_external_provenance": unverified,
                "independence_certified": False,
            }
    return results


def run(root):
    results = {}
    for stem in RC7_GRAPH_STEMS:
        graph_path = root / "Integration" / f"{stem}Dependencies.json"
        contract_path = graph_path.with_name(f"{stem}RouteContract.json")
        graph_bytes, contract_bytes = graph_path.read_bytes(), contract_path.read_bytes()
        graph, contract = json.loads(graph_bytes), json.loads(contract_bytes)
        original = audit(graph, contract)
        multi = audit_multi(graph, required_inputs=contract["required_inputs"])
        results[graph_path.name] = {
            "source_sha256": hashlib.sha256(graph_bytes).hexdigest(),
            "contract_sha256": hashlib.sha256(contract_bytes).hexdigest(),
            "original_rc7_audit": original,
            "multitarget_diagnostic": multi,
        }
    return {
        "status": "DIAGNOSTIC_EXECUTED",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "provenance_independence": "UNRESOLVED",
        "target_aliases": {target: sorted(aliases) for target, aliases in TARGETS.items()},
        "graphs": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = run(args.repo)
        args.out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.exit(2, f"ITG dependency audit failed: {error}\n")
    graphs = report["graphs"]
    routes = sum(len(graph["multitarget_diagnostic"]) for graph in graphs.values())
    print(f"{report['status']}: {len(graphs)} graphs, {routes} routes, {len(TARGETS)} targets")


if __name__ == "__main__":
    main()
