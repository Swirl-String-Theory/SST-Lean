"""Regression tests for the certification metadata and claims."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from DependencyAudit.audit import audit
from certification_report import CHECKS, claims, new_report, validate_report, write_report
from certify import check_axioms, check_registry, read_json, validate_parity_cases


class DependencyTests(unittest.TestCase):
    def setUp(self):
        self.graph = read_json("Integration/ElectronMassDependencies.json")
        self.contract = read_json("Integration/ElectronMassRouteContract.json")

    def test_baseline(self):
        routes = audit(self.graph, self.contract)
        canonical = routes["canonical_reconstructed_mass"]
        candidate = routes["independent_horn_candidate"]
        self.assertEqual(canonical["status"], "TARGET_DEPENDENT")
        self.assertEqual(len(canonical["target_paths"]), 3)
        self.assertEqual(candidate["status"], "UNRESOLVED")
        self.assertEqual(len(candidate["unresolved_inputs"]), 3)

    def test_omissions_even_when_route_status_is_unchanged(self):
        for node, dependency in (
            ("canonical_horn_radius", "measured_electron_mass"),
            ("canonical_horn_density", "measured_electron_mass"),
            ("independent_horn_candidate", "candidate_swirl_speed"),
        ):
            with self.subTest(node=node):
                graph = read_json("Integration/ElectronMassDependencies.json")
                graph["nodes"][node]["inputs"].remove(dependency)
                self.assertEqual(audit(graph)["canonical_reconstructed_mass"]["status"], "TARGET_DEPENDENT")
                self.assertEqual(audit(graph)["independent_horn_candidate"]["status"], "UNRESOLVED")
                with self.assertRaisesRegex(ValueError, "Omitted required dependency"):
                    audit(graph, self.contract)

    def test_missing_node(self):
        del self.graph["nodes"]["light_speed"]
        with self.assertRaisesRegex(ValueError, "Unknown inputs"):
            audit(self.graph, self.contract)

    def test_cycle(self):
        self.graph["nodes"]["canonical_swirl_speed"]["inputs"].append("canonical_horn_radius")
        self.graph["nodes"]["canonical_horn_radius"]["inputs"].append("canonical_swirl_speed")
        with self.assertRaisesRegex(ValueError, "Cycle in declared inputs"):
            audit(self.graph, self.contract)


class FineStructureDependencyTests(unittest.TestCase):
    def setUp(self):
        self.graph = read_json("Integration/FineStructureDependencies.json")
        self.contract = read_json("Integration/FineStructureRouteContract.json")

    def test_baseline(self):
        routes = audit(self.graph, self.contract)
        canonical = routes["canonical_alpha_dependent_circulation"]
        candidate = routes["independent_alpha_candidate"]
        self.assertEqual(canonical["status"], "TARGET_DEPENDENT")
        self.assertGreaterEqual(len(canonical["target_paths"]), 1)
        self.assertEqual(candidate["status"], "UNRESOLVED")
        self.assertEqual(len(candidate["unresolved_inputs"]), 3)

    def test_omissions_even_when_route_status_is_unchanged(self):
        for node, dependency in (
            ("canonical_swirl_speed", "fine_structure_constant"),
            ("canonical_horn_radius", "fine_structure_constant"),
            ("independent_alpha_candidate", "candidate_independent_geometry_length"),
        ):
            with self.subTest(node=node):
                graph = read_json("Integration/FineStructureDependencies.json")
                graph["nodes"][node]["inputs"].remove(dependency)
                self.assertEqual(
                    audit(graph)["canonical_alpha_dependent_circulation"]["status"], "TARGET_DEPENDENT")
                self.assertEqual(audit(graph)["independent_alpha_candidate"]["status"], "UNRESOLVED")
                with self.assertRaisesRegex(ValueError, "Omitted required dependency"):
                    audit(graph, self.contract)

    def test_missing_node(self):
        del self.graph["nodes"]["light_speed"]
        with self.assertRaisesRegex(ValueError, "Unknown inputs"):
            audit(self.graph, self.contract)

    def test_cycle(self):
        self.graph["nodes"]["canonical_swirl_speed"]["inputs"].append("canonical_horn_radius")
        self.graph["nodes"]["canonical_horn_radius"]["inputs"].append("canonical_swirl_speed")
        with self.assertRaisesRegex(ValueError, "Cycle in declared inputs"):
            audit(self.graph, self.contract)


class RouteBAlphaDependencyTests(unittest.TestCase):
    def setUp(self):
        self.graph = read_json("Integration/RouteBAlphaDependencies.json")
        self.contract = read_json("Integration/RouteBAlphaRouteContract.json")

    def test_baseline(self):
        routes = audit(self.graph, self.contract)
        canonical = routes["canonical_alpha_calibrated_geometry"]
        candidate = routes["route_b_alpha_candidate"]
        self.assertEqual(canonical["status"], "TARGET_DEPENDENT")
        self.assertGreaterEqual(len(canonical["target_paths"]), 1)
        self.assertEqual(candidate["status"], "UNRESOLVED")
        self.assertIn("L_cert", candidate["unresolved_inputs"])
        self.assertIn("DeltaF_pair", candidate["unresolved_inputs"])

    def test_missing_provenance_omission(self):
        graph = read_json("Integration/RouteBAlphaDependencies.json")
        graph["nodes"]["route_b_alpha_candidate"]["inputs"].remove("L_cert")
        with self.assertRaisesRegex(ValueError, "Omitted required dependency"):
            audit(graph, self.contract)

    def test_reclassify_unresolved_as_external_is_not_verified(self):
        graph = read_json("Integration/RouteBAlphaDependencies.json")
        for name in (
            "L_cert", "N_soft", "V_soft", "M_max", "DeltaF_pair",
            "overall_factor_half", "boundary_geometry", "regularization_and_subtraction",
        ):
            graph["nodes"][name] = {"kind": "external", "inputs": []}
        routes = audit(graph)
        self.assertEqual(routes["route_b_alpha_candidate"]["status"], "NO_DECLARED_TARGET_PATH")
        self.assertEqual(routes["route_b_alpha_candidate"]["unresolved_inputs"], [])
        self.assertEqual(routes["route_b_alpha_candidate"]["target_paths"], [])

    def test_target_dependent_geometry_selection(self):
        graph = read_json("Integration/RouteBAlphaDependencies.json")
        graph["nodes"]["L_cert"] = {
            "kind": "derived",
            "inputs": ["canonical_horn_radius"],
            "formula": "alpha-tuned geometry length",
        }
        routes = audit(graph)
        self.assertEqual(routes["route_b_alpha_candidate"]["status"], "TARGET_DEPENDENT")


class RubanCertificateTests(unittest.TestCase):
    def test_generator_sha_mismatch_exits_nonzero(self):
        root = Path(__file__).resolve().parents[1]
        fixture = root / "Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"
        self.assertTrue(fixture.is_file())
        with TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.xyz"
            bad.write_bytes(fixture.read_bytes() + b"\n# tampered\n")
            proc = subprocess.run(
                [sys.executable, "-B", "Verification/generate_ruban_t023_certificate.py", str(bad)],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("SHA mismatch", proc.stderr)


class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.registry = read_json("THEOREM_REGISTRY.json")
        self.mapping = read_json("CANON_MAPPING.json")

    def test_unresolved_with_proof(self):
        self.registry["theorems"][0]["formal_proof_status"] = "UNRESOLVED"
        with self.assertRaisesRegex(ValueError, "cannot register certified declarations"):
            check_registry(self.registry, self.mapping)

    def test_verified_without_proof(self):
        self.registry["theorems"][0]["declarations"] = []
        with self.assertRaisesRegex(ValueError, "needs Lean declarations"):
            check_registry(self.registry, self.mapping)

    def test_conditional_without_assumptions(self):
        self.registry["theorems"][1]["assumptions"] = []
        with self.assertRaisesRegex(ValueError, "needs explicit assumptions"):
            check_registry(self.registry, self.mapping)

    def test_unsupported_empirical_claim(self):
        self.registry["theorems"][0]["empirical_status"] = "PASS"
        with self.assertRaisesRegex(ValueError, "Unsupported empirical status"):
            check_registry(self.registry, self.mapping)

    def test_unauthorized_axiom_evidence(self):
        entry = self.registry["theorems"][0]
        payload = {"modules": ["SST"], "declarations": [
            {"theorem_id": entry["id"], "name": entry["declarations"][0], "axioms": ["sorryAx"]}
        ]}
        with patch("certify.lake", return_value=json.dumps(payload)):
            with self.assertRaisesRegex(ValueError, "Invalid axiom evidence"):
                check_axioms(self.registry, ["SST"])

    def test_missing_axiom_evidence(self):
        with patch("certify.lake", return_value='{"modules":["SST"],"declarations":[]}'):
            with self.assertRaisesRegex(ValueError, "Missing registered theorem axiom evidence"):
                check_axioms(self.registry, ["SST"])

    def test_unexecuted_parity_case(self):
        suite = read_json("Integration/WorkbenchParityCases.json")
        workbench = read_json("Integration/WorkbenchMapping.json")
        suite["cases"][0]["status"] = "PASS"
        with self.assertRaisesRegex(ValueError, "cannot claim a comparison"):
            validate_parity_cases(suite, self.registry, workbench)


class ReportTests(unittest.TestCase):
    def test_fabricated_gate_claims(self):
        for gate, field, value in (
            ("G2", "status", "PASS"),
            ("G5", "physical_closure", "PASS"),
            ("G7", "status", "PASS"),
            ("G8", "status", "PASS"),
            ("G9", "status", "PASS"),
        ):
            with self.subTest(gate=gate):
                report = new_report(False, False)
                report["gates"], report["execution_status"] = claims(report)
                report["gates"][gate][field] = value
                with self.assertRaisesRegex(ValueError, "claims differ"):
                    validate_report(report)

    def test_fabricated_independent_route(self):
        report = new_report(False, False)
        report["checks"]["dependency_audit"] = "PASS"
        report["dependency_audit"] = {"canonical": {"status": "TARGET_DEPENDENT"},
                                      "independent": {"status": "NO_DECLARED_TARGET_PATH"}}
        report["gates"], report["execution_status"] = claims(report)
        with self.assertRaisesRegex(ValueError, "Invalid G5 route claim"):
            validate_report(report)

    def test_offline_never_reports_source_verification(self):
        report = new_report(True, False)
        report["checks"]["source_content"] = "PASS"
        report["gates"], report["execution_status"] = claims(report)
        with self.assertRaisesRegex(ValueError, "Offline certification"):
            validate_report(report)

    def test_kernel_claim_requires_evidence(self):
        report = new_report(False, False)
        report["checks"]["kernel_replay"] = "PASS"
        report["gates"], report["execution_status"] = claims(report)
        with self.assertRaisesRegex(ValueError, "requires a module inventory"):
            validate_report(report)

    def test_reproducible_failure_report(self):
        report = new_report(False, False)
        report["checks"]["build"] = "PASS"
        report["checks"]["kernel_replay"] = "FAIL"
        report["theorems"] = [{"id": "SST_T009", "formal_proof_status": "VERIFIED",
                               "empirical_status": "NOT_RUN"}]
        with TemporaryDirectory() as directory:
            path = Path(directory) / "report.json"
            write_report(path, report)
            first = path.read_bytes()
            write_report(path, report)
            self.assertEqual(path.read_bytes(), first)
        self.assertEqual(report["execution_status"], "FAIL")
        self.assertEqual(report["theorems"][0]["formal_verification_execution"], "FAIL")
        self.assertEqual(report["gates"]["G6"]["status"], "NOT_RUN")
        self.assertEqual(set(report["checks"]), set(CHECKS))
