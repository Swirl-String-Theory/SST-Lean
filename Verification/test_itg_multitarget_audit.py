import hashlib
import json
from pathlib import Path
import unittest

from itg_multitarget_audit import RC7_GRAPH_STEMS, TARGETS, audit_multi, run


ROOT = Path(__file__).resolve().parents[1]


def graph_with_alpha():
    return {
        "routes": ["prediction"],
        "nodes": {
            "fine_structure_constant": {"kind": "external", "inputs": []},
            "measured_electron_mass": {"kind": "external", "inputs": []},
            "geometry": {"kind": "derived", "inputs": ["fine_structure_constant"]},
            "prediction": {"kind": "derived", "inputs": ["geometry"]},
        },
    }


class ITGMultitargetAuditTests(unittest.TestCase):
    def test_transitive_alpha_path(self):
        alpha = audit_multi(graph_with_alpha())["prediction"]["alpha"]
        self.assertEqual(alpha["status"], "TARGET_DEPENDENT")
        self.assertEqual(alpha["target_paths"], [["prediction", "geometry", "fine_structure_constant"]])
        self.assertFalse(alpha["independence_certified"])

    def test_explicit_alias_policy_for_all_eight_targets(self):
        aliases = {
            "alpha": "alpha_inverse",
            "mass": "m_e",
            "charge": "elementary_charge",
            "g": "g_e",
            "anomaly": "a_e",
            "bohr_radius": "a_0",
            "classical_radius": "r_e",
            "compton": "electron_reduced_compton_wavelength",
        }
        self.assertEqual(aliases.keys(), TARGETS.keys())
        for target, alias in aliases.items():
            with self.subTest(target=target):
                graph = graph_with_alpha()
                graph["nodes"][alias] = {"kind": "external", "inputs": []}
                graph["nodes"]["geometry"]["inputs"] = [alias]
                result = audit_multi(graph)["prediction"][target]
                self.assertEqual(result["status"], "TARGET_DEPENDENT")
                self.assertEqual(result["target_paths"], [["prediction", "geometry", alias]])

    def test_missing_target_stays_unresolved(self):
        g = audit_multi(graph_with_alpha())["prediction"]["g"]
        self.assertEqual(g["status"], "UNRESOLVED")
        self.assertEqual(g["target_nodes_in_graph"], [])

    def test_unknown_dependency_is_rejected(self):
        graph = graph_with_alpha()
        graph["nodes"]["geometry"]["inputs"] = ["missing"]
        with self.assertRaisesRegex(ValueError, "Unknown IDs at geometry.inputs"):
            audit_multi(graph)

    def test_unknown_selection_dependency_is_rejected(self):
        graph = graph_with_alpha()
        graph["nodes"]["geometry"]["selection_inputs"] = ["missing"]
        with self.assertRaisesRegex(ValueError, "Unknown IDs at geometry.selection_inputs"):
            audit_multi(graph)

    def test_required_dependency_cannot_be_replaced_by_a_selection_edge(self):
        graph = graph_with_alpha()
        graph["nodes"]["prediction"]["selection_inputs"] = ["measured_electron_mass"]
        with self.assertRaisesRegex(ValueError, "Omitted required input at prediction"):
            audit_multi(graph, required_inputs={"prediction": ["measured_electron_mass"]})

    def test_cycle_is_rejected(self):
        graph = graph_with_alpha()
        graph["nodes"]["geometry"]["inputs"] = ["prediction"]
        with self.assertRaisesRegex(ValueError, "Cycle in declared inputs"):
            audit_multi(graph)

    def test_selection_cycle_outside_route_is_rejected(self):
        graph = graph_with_alpha()
        graph["nodes"]["unused"] = {"kind": "external", "inputs": [], "selection_inputs": ["unused"]}
        with self.assertRaisesRegex(ValueError, "unused -> unused"):
            audit_multi(graph)

    def test_transitive_model_selection_is_reported_as_a_dependency(self):
        graph = graph_with_alpha()
        graph["nodes"]["model_choice"] = {"kind": "external", "inputs": [], "selection_inputs": ["a_e"]}
        graph["nodes"]["a_e"] = {"kind": "external", "inputs": []}
        graph["nodes"]["geometry"]["selection_inputs"] = ["model_choice"]
        result = audit_multi(graph)["prediction"]["anomaly"]
        selection = ["prediction", "geometry", "model_choice"]
        self.assertEqual(result["status"], "TARGET_DEPENDENT")
        self.assertEqual(result["target_paths"], [[*selection, "a_e"]])
        self.assertEqual(result["selection_paths"], [selection, [*selection, "a_e"]])

    def test_unresolved_leaf_is_reported(self):
        graph = graph_with_alpha()
        graph["nodes"]["geometry"] = {"kind": "unresolved", "inputs": []}
        result = audit_multi(graph)["prediction"]["alpha"]
        self.assertEqual(result["status"], "UNRESOLVED")
        self.assertEqual(result["unresolved_inputs"], ["geometry"])

    def test_unverified_external_provenance_keeps_missing_mass_path_unresolved(self):
        result = audit_multi(graph_with_alpha())["prediction"]["mass"]
        self.assertEqual(result["status"], "UNRESOLVED")
        self.assertEqual(result["target_paths"], [])
        self.assertEqual(result["target_nodes_in_graph"], ["measured_electron_mass"])
        self.assertEqual(result["unverified_external_provenance"], ["fine_structure_constant"])

    def test_unqualified_exposure_is_retained_for_all_targets(self):
        graph = graph_with_alpha()
        graph["nodes"]["geometry"]["retrospective_target_exposure"] = True
        graph["nodes"]["fine_structure_constant"]["provenance_verified"] = True
        targets = audit_multi(graph)["prediction"]
        for target, result in targets.items():
            with self.subTest(target=target):
                self.assertEqual(result["retrospective_exposure_nodes"], ["geometry"])
                self.assertEqual(result["status"], "TARGET_DEPENDENT" if target == "alpha" else "UNRESOLVED")

    def test_no_declared_target_path_never_certifies_independence(self):
        graph = graph_with_alpha()
        graph["nodes"]["fine_structure_constant"]["provenance_verified"] = True
        result = audit_multi(graph)["prediction"]["mass"]
        self.assertEqual(result["status"], "NO_DECLARED_TARGET_PATH")
        self.assertFalse(result["independence_certified"])

    def test_live_graphs_preserve_rc7_routes_and_cover_all_targets(self):
        report = run(ROOT)
        self.assertEqual(report["status"], "DIAGNOSTIC_EXECUTED")
        self.assertEqual(report["provenance_independence"], "UNRESOLVED")
        self.assertEqual(set(report["graphs"]), {f"{stem}Dependencies.json" for stem in RC7_GRAPH_STEMS})
        for stem in RC7_GRAPH_STEMS:
            with self.subTest(graph=stem):
                graph_path = ROOT / "Integration" / f"{stem}Dependencies.json"
                contract_path = graph_path.with_name(f"{stem}RouteContract.json")
                graph_bytes, contract_bytes = graph_path.read_bytes(), contract_path.read_bytes()
                graph, contract = json.loads(graph_bytes), json.loads(contract_bytes)
                result = report["graphs"][graph_path.name]
                self.assertEqual(result["source_sha256"], hashlib.sha256(graph_bytes).hexdigest())
                self.assertEqual(result["contract_sha256"], hashlib.sha256(contract_bytes).hexdigest())
                canonical, candidate = contract["canonical_route"], contract["candidate_route"]
                self.assertEqual(result["original_rc7_audit"][canonical]["status"], "TARGET_DEPENDENT")
                self.assertEqual(result["original_rc7_audit"][candidate]["status"], "UNRESOLVED")
                for route in graph["routes"]:
                    targets = result["multitarget_diagnostic"][route]
                    self.assertEqual(targets.keys(), TARGETS.keys())
                    self.assertFalse(any(item["independence_certified"] for item in targets.values()))


if __name__ == "__main__":
    unittest.main()
