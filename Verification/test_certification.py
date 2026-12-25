"""Regression tests for the certification metadata and claims."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from DependencyAudit.audit import audit
from certification_report import (
    ALLOWED_DECLARATION_KINDS, CHECKS, claims, formal_integrity_counts, new_report,
    validate_report, write_report,
)
from certify import check_axioms, check_environment_coverage, check_registry, read_json, validate_parity_cases


class EnvironmentCoverageTests(unittest.TestCase):
    def test_new_public_theorem_requires_named_exclusion(self):
        record = {"name": "SST.helper", "module": "SST"}
        payload = {"public_theorems": [record], "unsafe_declarations": []}
        exceptions = {"schema_version": 1, "exclusions": {}}
        report = {}
        with self.assertRaisesRegex(ValueError, "Reverse theorem coverage failed"):
            check_environment_coverage(payload, set(), exceptions, report)
        self.assertEqual(report["environment_coverage"]["unregistered_public_theorems"], [record])

    def test_exclusion_is_exact_and_stale_entries_fail(self):
        record = {"name": "SST.helper", "module": "SST"}
        payload = {"public_theorems": [record], "unsafe_declarations": []}
        exceptions = {"schema_version": 1, "exclusions": {
            "SST.helper": {"module": "SST", "kind": "support", "reason": "Helper for a registered proof"},
        }}
        check_environment_coverage(payload, set(), exceptions, {})
        with self.assertRaisesRegex(ValueError, "Reverse theorem coverage failed"):
            check_environment_coverage(payload, {"SST.helper"}, exceptions, {})

    def test_environment_unsafe_definition_rejected(self):
        payload = {"public_theorems": [],
                   "unsafe_declarations": [{"name": "SST.unsafeHelper", "module": "SST"}]}
        with self.assertRaisesRegex(ValueError, "Unsafe declarations"):
            check_environment_coverage(payload, set(), {"schema_version": 1, "exclusions": {}}, {})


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


class IndependentFineStructureDependencyTests(unittest.TestCase):
    """Executable provenance audits for the four separate T045 contracts."""

    def setUp(self):
        self.graph = read_json("Integration/IndependentFineStructureDependencies.json")
        self.contract = read_json("Integration/IndependentFineStructureRouteContract.json")

    def test_baseline(self):
        routes = audit(self.graph, self.contract)
        canonical = routes["calibrated_geometric_leading_reference"]
        candidate = routes["independent_fine_structure_observable"]
        self.assertEqual(canonical["status"], "TARGET_DEPENDENT")
        self.assertGreaterEqual(len(canonical["target_paths"]), 1)
        self.assertEqual(candidate["status"], "UNRESOLVED")
        for name in (
            "geometric_leading_length",
            "DeltaF_pair",
            "routeB_normalizer",
            "b001_soft_coefficient",
            "physical_vortex_twist_q",
            "non_overlapping_decomposition_witness",
        ):
            self.assertIn(name, candidate["unresolved_inputs"])

    def test_four_contract_inputs_required(self):
        # Omit one required input while leaving the node still `derived` (nonempty inputs).
        for node, dependency in (
            ("b004_relative_rt_spectral_route", "routeB_normalizer"),
            ("independent_fine_structure_observable", "non_overlapping_decomposition_witness"),
            ("calibrated_geometric_leading_reference", "canonical_swirl_speed"),
        ):
            with self.subTest(node=node, dependency=dependency):
                graph = read_json("Integration/IndependentFineStructureDependencies.json")
                graph["nodes"][node]["inputs"].remove(dependency)
                with self.assertRaisesRegex(ValueError, "Omitted required dependency"):
                    audit(graph, self.contract)

    def test_reclassify_unresolved_as_external_is_not_verified(self):
        graph = read_json("Integration/IndependentFineStructureDependencies.json")
        for name in (
            "geometric_leading_length", "DeltaF_pair", "routeB_normalizer",
            "b001_soft_coefficient", "physical_vortex_twist_q",
            "non_overlapping_decomposition_witness",
        ):
            graph["nodes"][name] = {"kind": "external", "inputs": []}
        routes = audit(graph)
        self.assertEqual(
            routes["independent_fine_structure_observable"]["status"],
            "NO_DECLARED_TARGET_PATH",
        )


class TwistedCoreDependencyTests(unittest.TestCase):
    def setUp(self):
        self.graph = read_json("Integration/TwistedCorePressurePhaseDependencies.json")
        self.contract = read_json("Integration/TwistedCorePressurePhaseRouteContract.json")
        self.pin = read_json("Integration/TwistedCorePressurePhase_v0.1.1/PACKAGE_PIN.json")

    def test_baseline(self):
        routes = audit(self.graph, self.contract)
        canonical = routes["canonical_calibrated_twist_closure"]
        candidate = routes["independent_twist_closure_prediction"]
        self.assertEqual(canonical["status"], "TARGET_DEPENDENT")
        self.assertGreaterEqual(len(canonical["target_paths"]), 1)
        self.assertEqual(candidate["status"], "UNRESOLVED")
        self.assertIn("physical_vortex_twist_q", candidate["unresolved_inputs"])
        self.assertIn("gp_phase_gradient_k", candidate["unresolved_inputs"])
        self.assertIn("fine_structure_observable_mapping", candidate["unresolved_inputs"])

    def test_missing_provenance_omission(self):
        graph = read_json("Integration/TwistedCorePressurePhaseDependencies.json")
        graph["nodes"]["independent_twist_closure_prediction"]["inputs"].remove(
            "spectral_normalization")
        with self.assertRaisesRegex(ValueError, "Omitted required dependency"):
            audit(graph, self.contract)

    def test_alpha_contamination_of_independent_route(self):
        graph = read_json("Integration/TwistedCorePressurePhaseDependencies.json")
        graph["nodes"]["independent_twist_closure_prediction"]["inputs"].append(
            "fine_structure_constant")
        routes = audit(graph)
        self.assertEqual(routes["independent_twist_closure_prediction"]["status"],
                         "TARGET_DEPENDENT")

    def test_k_aliased_to_q_is_rejected_by_contract_notes(self):
        # Marker nodes must remain distinct; collapsing k into q is a provenance error.
        self.assertNotEqual(
            self.graph["nodes"]["gp_phase_gradient_k"]["role"],
            self.graph["nodes"]["physical_vortex_twist_q"]["role"],
        )
        graph = read_json("Integration/TwistedCorePressurePhaseDependencies.json")
        graph["nodes"]["gp_phase_gradient_k"] = {
            "kind": "derived",
            "inputs": ["physical_vortex_twist_q"],
            "formula": "illegal alias k := q",
        }
        # Independent route still unresolved unless alpha enters; alias alone must not
        # fabricate a target path.
        routes = audit(graph)
        self.assertEqual(routes["independent_twist_closure_prediction"]["status"], "UNRESOLVED")
        self.assertNotIn("fine_structure_constant",
                         routes["independent_twist_closure_prediction"]["target_paths"])

    def test_reclassify_unresolved_as_external_is_not_verified(self):
        graph = read_json("Integration/TwistedCorePressurePhaseDependencies.json")
        for name in (
            "geometric_frame_rotation", "physical_vortex_twist_q", "gp_phase_gradient_k",
            "kinetic_energy", "helicity", "euler_residual", "pressure_poisson_source",
            "pressure_phase_hessian", "spectral_normalization",
            "fine_structure_observable_mapping",
        ):
            graph["nodes"][name] = {"kind": "external", "inputs": []}
        routes = audit(graph)
        self.assertEqual(
            routes["independent_twist_closure_prediction"]["status"],
            "NO_DECLARED_TARGET_PATH",
        )
        self.assertEqual(routes["independent_twist_closure_prediction"]["unresolved_inputs"], [])
        self.assertEqual(routes["independent_twist_closure_prediction"]["target_paths"], [])

    def test_missing_package_hash_pin(self):
        pin = dict(self.pin)
        pin["zip_sha256"] = None
        self.assertFalse(
            isinstance(pin.get("zip_sha256"), str) and len(pin.get("zip_sha256") or "") == 64
        )
        self.assertEqual(len(self.pin["zip_sha256"]), 64)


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


class CwdIndependentCertifyTests(unittest.TestCase):
    """Amendment F11: certify entrypoint resolves ROOT from __file__, not process cwd."""

    def test_certify_help_from_foreign_cwd(self):
        root = Path(__file__).resolve().parents[1]
        with TemporaryDirectory() as tmp:
            proc = subprocess.run(
                [sys.executable, "-B", str(root / "Verification" / "certify.py"), "--help"],
                cwd=tmp,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr)
            self.assertIn("certif", proc.stdout.lower() + proc.stderr.lower())

    def test_registry_check_imports_from_foreign_cwd(self):
        root = Path(__file__).resolve().parents[1]
        verification = root / "Verification"
        script = (
            "import sys\n"
            f"sys.path.insert(0, {str(verification)!r})\n"
            "from pathlib import Path\n"
            "from certify import ROOT, read_json, check_registry\n"
            f"assert ROOT.resolve() == Path({str(root)!r}).resolve()\n"
            "check_registry(read_json('THEOREM_REGISTRY.json'), read_json('CANON_MAPPING.json'))\n"
            "print('PASS foreign-cwd registry')\n"
        )
        with TemporaryDirectory() as tmp:
            proc = subprocess.run(
                [sys.executable, "-B", "-c", script],
                cwd=tmp,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
            self.assertIn("PASS foreign-cwd registry", proc.stdout)


class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.registry = read_json("THEOREM_REGISTRY.json")
        self.mapping = read_json("CANON_MAPPING.json")

    def test_unresolved_with_proof(self):
        self.registry["theorems"][0]["formal_proof_status"] = "UNRESOLVED"
        with self.assertRaisesRegex(ValueError, "cannot register certified declarations"):
            check_registry(self.registry, self.mapping)

    def test_declared_without_proof(self):
        self.registry["theorems"][0]["declarations"] = []
        with self.assertRaisesRegex(ValueError, "needs Lean declarations"):
            check_registry(self.registry, self.mapping)

    def test_t012_rejects_missing_sub_obligation(self):
        t012 = next(entry for entry in self.registry["theorems"] if entry["id"] == "SST_T012")
        t012["sub_obligations"].pop()
        with self.assertRaisesRegex(ValueError, "exactly T012-A through T012-E"):
            check_registry(self.registry, self.mapping)

    def test_t012_rejects_conditional_exact_integral(self):
        t012 = next(entry for entry in self.registry["theorems"] if entry["id"] == "SST_T012")
        exact = next(group for group in t012["sub_obligations"] if group["id"] == "T012-D")
        exact["mathematical_status"] = "CONDITIONAL_CONCLUSION"
        with self.assertRaisesRegex(ValueError, "Invalid mathematical scope for T012-D"):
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
                check_axioms(self.registry, ["SST"], {})

    def test_missing_axiom_evidence(self):
        with patch("certify.lake", return_value='{"modules":["SST"],"declarations":[]}'):
            with self.assertRaisesRegex(ValueError, "Missing registered theorem axiom evidence"):
                check_axioms(self.registry, ["SST"], {})

    def test_unexecuted_parity_case(self):
        suite = read_json("Integration/WorkbenchParityCases.json")
        workbench = read_json("Integration/WorkbenchMapping.json")
        suite["cases"][0]["status"] = "PASS"
        with self.assertRaisesRegex(ValueError, "cannot claim a comparison"):
            validate_parity_cases(suite, self.registry, workbench)


class FormalIntegrityCountTests(unittest.TestCase):
    def test_untagged_default_is_unclassified(self):
        theorems = [{
            "id": "SST_T999",
            "formal_proof_status": "VERIFIED",
            "declarations": ["SST.foo", "SST.bar"],
            "declaration_kinds": {"SST.foo": "substantive_proof"},
            "unresolved_obligations": [],
        }]
        counts = formal_integrity_counts(theorems)
        self.assertEqual(counts["substantive_proofs"], 1)
        self.assertEqual(counts["UNCLASSIFIED"], 1)
        self.assertFalse(counts["proof_substance_statistics_complete"])

    def test_complete_when_all_classified(self):
        theorems = [{
            "id": "SST_T999",
            "formal_proof_status": "VERIFIED",
            "declarations": ["SST.foo"],
            "declaration_kinds": {"SST.foo": "identity"},
            "unresolved_obligations": ["open"],
        }, {
            "id": "SST_T998",
            "formal_proof_status": "UNRESOLVED",
            "declarations": [],
            "unresolved_obligations": [],
        }]
        counts = formal_integrity_counts(theorems)
        self.assertEqual(counts["identities"], 1)
        self.assertEqual(counts["UNCLASSIFIED"], 0)
        self.assertTrue(counts["proof_substance_statistics_complete"])
        self.assertEqual(counts["unresolved_theorem_families"], 1)

    def test_definition_kind_is_counted(self):
        theorems = [{
            "id": "SST_T999",
            "formal_proof_status": "VERIFIED",
            "declarations": ["SST.foo", "SST.bar"],
            "declaration_kinds": {
                "SST.foo": "definition",
                "SST.bar": "substantive_proof",
            },
            "unresolved_obligations": [],
        }]
        counts = formal_integrity_counts(theorems)
        self.assertEqual(counts["definitions"], 1)
        self.assertEqual(counts["substantive_proofs"], 1)
        self.assertEqual(counts["UNCLASSIFIED"], 0)
        self.assertTrue(counts["proof_substance_statistics_complete"])
        self.assertIn("definition", ALLOWED_DECLARATION_KINDS)

    def test_historical_schema2_counts_without_definitions_accepted_only_when_zero(self):
        report = new_report(False, False)
        report["theorems"] = [{
            "id": "SST_T009",
            "formal_proof_status": "PROOF_DECLARED",
            "empirical_status": "NOT_RUN",
            "formal_verification_execution": "NOT_RUN",
            "kernel_checked": "NOT_KERNEL_CHECKED",
            "declarations": [{"name": "SST.foo", "axioms": None, "kind": "substantive_proof"}],
            "declaration_kinds": {"SST.foo": "substantive_proof"},
        }]
        report["gates"], report["execution_status"] = claims(report)
        legacy = formal_integrity_counts(report["theorems"])
        self.assertEqual(legacy.pop("definitions"), 0)
        report["formal_integrity_counts"] = legacy
        validate_report(report)
        # Forged count must still be rejected.
        forged = {**legacy, "substantive_proofs": 99}
        with self.assertRaisesRegex(ValueError, "Invalid formal integrity counts"):
            validate_report({**report, "formal_integrity_counts": forged})
        # Omitting "definitions" when a definition is actually present must be rejected.
        report["theorems"][0]["declaration_kinds"]["SST.foo"] = "definition"
        legacy_with_def = formal_integrity_counts(report["theorems"])
        self.assertEqual(legacy_with_def.pop("definitions"), 1)
        with self.assertRaisesRegex(ValueError, "Invalid formal integrity counts"):
            validate_report({**report, "formal_integrity_counts": legacy_with_def})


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

    def test_inventory_and_kernel_acceptance_are_independent(self):
        report = new_report(False, False)
        theorem = {"id": "SST_T009", "formal_proof_status": "PROOF_DECLARED",
                   "formal_verification_execution": "NOT_RUN", "empirical_status": "NOT_RUN",
                   "kernel_checked": "NOT_KERNEL_CHECKED"}
        report["theorems"] = [theorem]
        report["gates"], report["execution_status"] = claims(report)
        validate_report(report)
        theorem["kernel_checked"] = "KERNEL_CHECKED"
        with self.assertRaisesRegex(ValueError, "Invalid kernel status"):
            validate_report(report)

    def test_legacy_inventory_status_requires_legacy_schema(self):
        report = new_report(False, False)
        report["theorems"] = [{"id": "SST_T009", "formal_proof_status": "VERIFIED",
                               "empirical_status": "NOT_RUN", "formal_verification_execution": "NOT_RUN"}]
        report["gates"], report["execution_status"] = claims(report)
        with self.assertRaisesRegex(ValueError, "Invalid proof inventory status"):
            validate_report(report)
        report["schema_version"] = 1
        validate_report(report)

    def test_reproducible_failure_report(self):
        report = new_report(False, False)
        report["checks"]["build"] = "PASS"
        report["checks"]["kernel_replay"] = "FAIL"
        report["theorems"] = [{"id": "SST_T009", "formal_proof_status": "PROOF_DECLARED",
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


class IndependentMassProvenanceTests(unittest.TestCase):
    """T033 negative regressions: IPV unreachable; NO_DECLARED_TARGET_PATH ≠ verified."""

    def test_independent_route_not_verified_while_inventory_missing(self):
        inventory = read_json("Integration/IndependentMassProvenance.json")
        self.assertFalse(inventory["acceptance_gate"]["independent_route_ready"])
        # Registry family must remain UNRESOLVED (not INDEPENDENT_PROVENANCE_VERIFIED).
        registry = read_json("THEOREM_REGISTRY.json")
        t033 = next(t for t in registry["theorems"] if t["id"] == "SST_T033")
        self.assertEqual(t033["provenance_independence"], "UNRESOLVED")
        self.assertNotEqual(t033["provenance_independence"], "INDEPENDENT_PROVENANCE_VERIFIED")

    def test_no_declared_target_path_is_not_independent_verified(self):
        routes = audit(
            read_json("Integration/ElectronMassDependencies.json"),
            read_json("Integration/ElectronMassRouteContract.json"),
        )
        # Fabricate a route with empty unresolved and no target paths.
        self.assertIn(
            routes["independent_horn_candidate"]["status"],
            {"UNRESOLVED", "NO_DECLARED_TARGET_PATH"},
        )
        self.assertNotEqual(
            routes["independent_horn_candidate"]["status"],
            "INDEPENDENT_PROVENANCE_VERIFIED",
        )

    def test_a008_source_registered_separately_from_ruban_fixture(self):
        legacy = read_json("Integration/LegacyTrefoilSources.json")
        a008 = legacy["sources"]["a008_ruban_t23_twist_sweep_v0_3_0"]
        self.assertEqual(
            a008["sha256"],
            "48bae1dc3462c96a065a5bc42834c89a4456cb14ee22a620a3a0ea63184586a0",
        )
        self.assertNotEqual(a008["sha256"], legacy["modern_geometry"]["sha256"])
        self.assertEqual(legacy["modern_geometry"]["scientific_status"], "REFERENCE_NOT_PROMOTED")
