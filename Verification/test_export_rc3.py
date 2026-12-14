"""Regression tests for the RC3 export's qualification decision and evidence binding."""

from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest

from certification_report import claims, new_report
from export_rc3 import (
    ACCEPTANCE, CI, POLICY, PRE_EDIT, PYTHON_LOGS, RC2_REPORT, RC3_REPORT, REMEDIATION, REVIEW,
    ROOT, ROUTE_B, SCHEMA_VERSION, VERSION, WORKBENCH_AFTER, WORKBENCH_BEFORE, WORKBENCH_PIN,
    acceptance_ledger, archive, json_bytes, normalized, parse, sha, verify_export,
)


class RC3ExportTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        self.documents = {
            name: (ROOT / name).read_bytes() for name in (POLICY, REMEDIATION, ROUTE_B, WORKBENCH_PIN, CI)
        }
        self.documents[REMEDIATION] = re.sub(
            rb"(?m)^(\| F6 \|[^|]*\|) [A-Z_]+ \|", rb"\1 PARTIAL |", self.documents[REMEDIATION],
        )
        snapshot = {
            location: {
                "expected": len(pin["sha256_manifest"]), "missing": [], "changed": [],
                "sha256_manifest": pin["sha256_manifest"],
            }
            for location, pin in parse(self.documents[WORKBENCH_PIN]).items()
        }
        self.evidence = {
            PRE_EDIT: json_bytes({"checks": {"kernel_replay": "FAIL"}}),
            RC2_REPORT: json_bytes({"checks": {"kernel_replay": "PASS"}}),
            WORKBENCH_BEFORE: json_bytes(snapshot),
            WORKBENCH_AFTER: json_bytes(snapshot),
            **{name: b"Ran 10 tests in 0.1s\n\nOK\n" for name in PYTHON_LOGS.values()},
        }

    def setup_archives(self, close_requirements=False, review_verdict=None):
        if close_requirements:
            for name in (REMEDIATION, ROUTE_B):
                self.documents[name] = re.sub(rb" \| (PARTIAL|UNRESOLVED) \|", b" | PASS |", self.documents[name])
        cert = new_report(False, False)
        cert["schema_version"] = 1  # Historical RC3 certificate layout.
        for check in cert["checks"].keys() - {"cache_bootstrap"}:
            cert["checks"][check] = "PASS"
        routes = {"canonical": {"status": "TARGET_DEPENDENT"}, "independent": {"status": "UNRESOLVED"}}
        for audit in ("dependency_audit", "fine_structure_dependency_audit", "route_b_dependency_audit",
                      "twisted_core_dependency_audit"):
            cert[audit] = routes
        cert["t045_independent_fs_dependency_audit"] = routes
        cert["kernel_modules"] = ["SST"]
        cert["local_sha256_lf"] = {name: sha(normalized(data)) for name, data in self.documents.items()}
        cert["theorems"] = [{
            "id": "SST_T001", "formal_proof_status": "VERIFIED", "formal_verification_execution": "PASS",
            "empirical_status": "NOT_RUN", "declarations": [{"name": "SST.test", "axioms": []}],
        }]
        cert["gates"], cert["execution_status"] = claims(cert)
        self.evidence[RC3_REPORT] = json_bytes(cert)
        self.source = archive(self.out, "SOURCE", self.documents)
        self.numerical = archive(self.out, "NUMERICAL_EVIDENCE", {"fixture": b"numeric evidence"})
        if review_verdict is not None:
            self.evidence[REVIEW] = json_bytes({
                "schema_version": 1, "reviewer": "Test fixture", "revision": "test fixture",
                "reviewed_on": "2026-12-12", "source_manifest_sha256": self.source["manifest_sha256"],
                "certificate_sha256": sha(self.evidence[RC3_REPORT]),
                "families": {"SST_T001": {
                    "status": review_verdict, "declarations": ["SST.test"], "review": "Test fixture",
                }},
            })
        return acceptance_ledger(self.evidence[RC3_REPORT], self.source, self.numerical, self.documents, self.evidence)

    def write_export(self, ledger, index_flag=None):
        raw = json_bytes(ledger)
        cert = archive(self.out, "CERTIFICATION_EVIDENCE", self.evidence | {ACCEPTANCE: raw})
        (self.out / ACCEPTANCE).write_bytes(raw)
        index = {
            "schema_version": SCHEMA_VERSION, "release": VERSION, "acceptance_sha256": sha(raw),
            "RELEASE_QUALIFIED": ledger["RELEASE_QUALIFIED"] if index_flag is None else index_flag,
            "archives": {"SOURCE": self.source, "CERTIFICATION_EVIDENCE": cert, "NUMERICAL_EVIDENCE": self.numerical},
        }
        (self.out / "EXPORT_INDEX.json").write_bytes(json_bytes(index))

    def test_open_required_items_keep_candidate_unqualified(self):
        ledger = self.setup_archives()
        self.write_export(ledger)
        self.assertIn("F6", ledger["blockers"])
        self.assertIn("P2-RELEASE-REVIEW", ledger["blockers"])
        self.assertIs(verify_export(self.out)["RELEASE_QUALIFIED"], False)

    def test_index_flag_must_match_decision(self):
        self.write_export(self.setup_archives(), index_flag=True)
        with self.assertRaisesRegex(ValueError, "Release flags"):
            verify_export(self.out)

    def test_loose_ledger_flag_must_match_embedded_copy(self):
        ledger = self.setup_archives()
        self.write_export(ledger)
        ledger["RELEASE_QUALIFIED"] = True
        (self.out / ACCEPTANCE).write_bytes(json_bytes(ledger))
        with self.assertRaisesRegex(ValueError, "Loose acceptance ledger differs"):
            verify_export(self.out)

    def test_index_digest_must_bind_ledger(self):
        self.write_export(self.setup_archives())
        path = self.out / "EXPORT_INDEX.json"
        index = parse(path.read_bytes())
        index["acceptance_sha256"] = "0" * 64
        path.write_bytes(json_bytes(index))
        with self.assertRaisesRegex(ValueError, "acceptance digest mismatch"):
            verify_export(self.out)

    def test_matching_true_flags_cannot_override_open_evidence(self):
        ledger = self.setup_archives()
        ledger["RELEASE_QUALIFIED"] = True
        self.write_export(ledger)
        with self.assertRaisesRegex(ValueError, "Release flags"):
            verify_export(self.out)

    def test_missing_requirement_even_with_same_record_count(self):
        ledger = self.setup_archives()
        ledger["requirements"]["F99"] = ledger["requirements"].pop("F6")
        self.write_export(ledger)
        with self.assertRaisesRegex(ValueError, r"missing=\['F6'\], extra=\['F99'\]"):
            verify_export(self.out)

    def test_missing_requirement_in_source_rows(self):
        self.documents[REMEDIATION] = re.sub(rb"(?m)^\| F6 \|.*\n", b"", self.documents[REMEDIATION])
        with self.assertRaisesRegex(ValueError, r"missing=\['F6'\]"):
            self.setup_archives()

    def test_claimed_pass_must_match_source_rows(self):
        ledger = self.setup_archives()
        ledger["requirements"]["F6"]["status"] = "PASS"
        self.write_export(ledger)
        with self.assertRaisesRegex(ValueError, "ledger does not match the verified evidence"):
            verify_export(self.out)

    def test_closed_required_items_allow_qualification(self):
        ledger = self.setup_archives(close_requirements=True, review_verdict="PASS")
        self.write_export(ledger)
        self.assertEqual(ledger["blockers"], [])
        self.assertEqual(ledger["requirements"]["P2-EMPIRICAL"]["status"], "NOT_RUN")
        self.assertIs(verify_export(self.out)["RELEASE_QUALIFIED"], True)

    def test_failed_review_remains_a_blocker(self):
        ledger = self.setup_archives(close_requirements=True, review_verdict="FAIL")
        self.write_export(ledger)
        self.assertEqual(ledger["blockers"], ["P2-RELEASE-REVIEW"])
        self.assertIs(verify_export(self.out)["RELEASE_QUALIFIED"], False)

    def test_review_for_other_source_is_rejected(self):
        ledger = self.setup_archives(close_requirements=True, review_verdict="PASS")
        review = parse(self.evidence[REVIEW])
        review["source_manifest_sha256"] = "0" * 64
        self.evidence[REVIEW] = json_bytes(review)
        self.write_export(ledger)
        with self.assertRaisesRegex(ValueError, "review does not bind"):
            verify_export(self.out)
