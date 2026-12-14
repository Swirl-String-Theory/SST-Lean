"""Regression tests for the RC4 export's qualification decision and evidence binding."""

import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest

from certification_report import claims, new_report
import export_rc3
from export_rc4 import (
    ACCEPTANCE, BOUND_DOCUMENTS, HOPF_FROZEN_OPEN, HOPF_IDS, HOPF_LOG, HOPF_REVIEW, POLICY, PRE_EDIT,
    PYTHON_LOGS, RC2_PRE_EDIT, RC2_REPORT, RC3_REPORT, RC4_REPORT, REGISTRY, REMEDIATION, REQUIRED_EXTRAS,
    REVIEW, REVIEW_DOCUMENTS, ROOT, ROUTE_B, SCHEMA_VERSION, SOURCE_HASHES, VERSION, WORKBENCH_AFTER,
    WORKBENCH_BEFORE, WORKBENCH_PIN, acceptance_ledger, archive, hopf_evidence, json_bytes, normalized,
    parse, record_workbench_before, sha, source_hashes, t012_obligations, verify_export,
)


def replace_policy(raw, **changes):
    policy = parse(raw)
    policy.update(changes)
    return json.dumps(policy, indent=2, ensure_ascii=False).encode() + b"\n"


class RC4ExportTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        self.documents = {name: (ROOT / name).read_bytes() for name in {*BOUND_DOCUMENTS, *REQUIRED_EXTRAS}}
        snapshot = {
            location: {
                "expected": len(pin["sha256_manifest"]), "missing": [], "changed": [],
                "sha256_manifest": pin["sha256_manifest"],
            }
            for location, pin in parse(self.documents[WORKBENCH_PIN]).items()
        }
        self.evidence = {
            PRE_EDIT: json_bytes({"checks": {"kernel_replay": "FAIL"}}),
            RC3_REPORT: json_bytes({"checks": {"kernel_replay": "PASS"}}),
            RC2_PRE_EDIT: json_bytes({"checks": {"kernel_replay": "FAIL"}}),
            RC2_REPORT: json_bytes({"checks": {"kernel_replay": "PASS"}}),
            WORKBENCH_BEFORE: json_bytes(snapshot),
            WORKBENCH_AFTER: json_bytes(snapshot),
            **{name: b"Ran 10 tests in 0.1s\n\nOK\n" for name in PYTHON_LOGS.values()},
        }
        self.numerical_entries = {HOPF_LOG: b"Ran 9 tests in 2.8s\n\nOK\n", "fixture": b"numeric evidence"}

    def setup_archives(self, close_requirements=False, review_verdict=None, policy_flag=None):
        if close_requirements:
            for name in (REMEDIATION, ROUTE_B):
                self.documents[name] = re.sub(rb" \| (PARTIAL|UNRESOLVED) \|", b" | PASS |", self.documents[name])
        if policy_flag is not None:
            self.documents[POLICY] = replace_policy(self.documents[POLICY], RELEASE_QUALIFIED=policy_flag)
        cert = new_report(False, False)
        cert["schema_version"] = 1  # Historical RC4 certificate layout.
        for check in cert["checks"].keys() - {"cache_bootstrap"}:
            cert["checks"][check] = "PASS"
        routes = {"canonical": {"status": "TARGET_DEPENDENT"}, "independent": {"status": "UNRESOLVED"}}
        for audit in ("dependency_audit", "fine_structure_dependency_audit", "route_b_dependency_audit",
                      "twisted_core_dependency_audit"):
            cert[audit] = routes
        cert["t045_independent_fs_dependency_audit"] = routes
        cert["kernel_modules"] = ["SST"]
        cert["local_sha256_lf"] = {name: sha(normalized(self.documents[name])) for name in BOUND_DOCUMENTS}
        cert["theorems"] = [{
            "id": "SST_T012", "formal_proof_status": "VERIFIED", "formal_verification_execution": "PASS",
            "empirical_status": "NOT_RUN", "declarations": [{"name": "SST.test", "axioms": []}],
        }]
        cert["gates"], cert["execution_status"] = claims(cert)
        self.evidence[RC4_REPORT] = json_bytes(cert)
        self.source = archive(self.out, "SOURCE", self.documents)
        self.numerical = archive(self.out, "NUMERICAL_EVIDENCE", self.numerical_entries)
        if review_verdict is not None:
            self.evidence[REVIEW] = json_bytes({
                "schema_version": 1, "reviewer": "Test fixture", "revision": "test fixture",
                "reviewed_on": "2026-12-12", "source_manifest_sha256": self.source["manifest_sha256"],
                "certificate_sha256": sha(self.evidence[RC4_REPORT]),
                "families": {"SST_T012": {
                    "status": review_verdict, "declarations": ["SST.test"], "review": "Test fixture",
                }},
            })
        return acceptance_ledger(self.evidence[RC4_REPORT], self.source, self.numerical, self.documents,
                                 self.evidence, self.numerical_entries)

    def write_export(self, ledger, index_flag=None, source_record=None):
        raw = json_bytes(ledger)
        evidence = self.evidence | {name: self.documents[name] for name in REVIEW_DOCUMENTS}
        evidence[SOURCE_HASHES] = json_bytes(source_hashes(self.documents) if source_record is None else source_record)
        evidence[ACCEPTANCE] = raw
        cert = archive(self.out, "CERTIFICATION_EVIDENCE", evidence)
        (self.out / ACCEPTANCE).write_bytes(raw)
        index = {
            "schema_version": SCHEMA_VERSION, "release": VERSION, "acceptance_sha256": sha(raw),
            "RELEASE_QUALIFIED": ledger["RELEASE_QUALIFIED"] if index_flag is None else index_flag,
            "archives": {"SOURCE": self.source, "CERTIFICATION_EVIDENCE": cert, "NUMERICAL_EVIDENCE": self.numerical},
        }
        (self.out / "EXPORT_INDEX.json").write_bytes(json_bytes(index))

    def verify(self):
        return verify_export(self.out, trusted_policy=self.documents[POLICY])

    def test_open_required_items_keep_candidate_unqualified(self):
        ledger = self.setup_archives()
        self.write_export(ledger)
        self.assertIn("F6", ledger["blockers"])
        self.assertIn("P2-RELEASE-REVIEW", ledger["blockers"])
        self.assertIs(self.verify()["RELEASE_QUALIFIED"], False)

    def test_ledger_records_open_hopf_items_and_registry_obligations(self):
        ledger = self.setup_archives()
        for key, status in HOPF_FROZEN_OPEN.items():
            self.assertEqual(ledger["t012_hopf_evidence"][key]["status"], status)
        self.assertEqual(set(ledger["t012_hopf_evidence"]), set(HOPF_IDS))
        self.assertEqual(ledger["t012_unresolved_obligations"], t012_obligations(self.documents[REGISTRY]))
        self.assertEqual(ledger["hopf_numerical_tests"], 9)
        self.assertEqual(ledger["scientific_status"], "EXPLORATORY_NOT_CERTIFIED")

    def test_historical_replay_keeps_rc2_and_rc4_language(self):
        detail = self.setup_archives()["requirements"]["P0-HISTORICAL-REPLAY"]
        self.assertEqual(detail["status"], "PARTIAL")
        self.assertIn("RC3BaselineInvestigation.md", detail["evidence"])
        self.assertIn("RC4 pre-edit kernel replay: FAIL", detail["evidence"])

    def test_index_flag_must_match_decision(self):
        self.write_export(self.setup_archives(), index_flag=True)
        with self.assertRaisesRegex(ValueError, "Release flags"):
            self.verify()

    def test_loose_ledger_flag_must_match_embedded_copy(self):
        ledger = self.setup_archives()
        self.write_export(ledger)
        ledger["RELEASE_QUALIFIED"] = True
        (self.out / ACCEPTANCE).write_bytes(json_bytes(ledger))
        with self.assertRaisesRegex(ValueError, "Loose acceptance ledger differs"):
            self.verify()

    def test_index_digest_must_bind_ledger(self):
        self.write_export(self.setup_archives())
        path = self.out / "EXPORT_INDEX.json"
        index = parse(path.read_bytes())
        index["acceptance_sha256"] = "0" * 64
        path.write_bytes(json_bytes(index))
        with self.assertRaisesRegex(ValueError, "acceptance digest mismatch"):
            self.verify()

    def test_claimed_pass_must_match_source_rows(self):
        ledger = self.setup_archives()
        ledger["requirements"]["F6"]["status"] = "PASS"
        self.write_export(ledger)
        with self.assertRaisesRegex(ValueError, "ledger does not match the verified evidence"):
            self.verify()

    def test_closed_requirements_still_need_policy_flag(self):
        ledger = self.setup_archives(close_requirements=True, review_verdict="PASS")
        self.write_export(ledger)
        self.assertEqual(ledger["blockers"], [])
        self.assertIs(ledger["policy_release_flag"], False)
        self.assertIs(self.verify()["RELEASE_QUALIFIED"], False)

    def test_closed_requirements_and_policy_flag_allow_qualification(self):
        ledger = self.setup_archives(close_requirements=True, review_verdict="PASS", policy_flag=True)
        self.write_export(ledger)
        self.assertEqual(ledger["requirements"]["P2-EMPIRICAL"]["status"], "NOT_RUN")
        self.assertIs(self.verify()["RELEASE_QUALIFIED"], True)

    def test_failed_review_remains_a_blocker(self):
        ledger = self.setup_archives(close_requirements=True, review_verdict="FAIL", policy_flag=True)
        self.write_export(ledger)
        self.assertEqual(ledger["blockers"], ["P2-RELEASE-REVIEW"])
        self.assertIs(self.verify()["RELEASE_QUALIFIED"], False)

    def test_review_for_other_source_is_rejected(self):
        ledger = self.setup_archives(close_requirements=True, review_verdict="PASS")
        review = parse(self.evidence[REVIEW])
        review["source_manifest_sha256"] = "0" * 64
        self.evidence[REVIEW] = json_bytes(review)
        self.write_export(ledger)
        with self.assertRaisesRegex(ValueError, "review does not bind"):
            self.verify()

    def test_tampered_source_hash_record_is_rejected(self):
        ledger = self.setup_archives()
        record = source_hashes(self.documents)
        record[HOPF_REVIEW] = "0" * 64
        self.write_export(ledger, source_record=record)
        with self.assertRaisesRegex(ValueError, "Source hash record differs"):
            self.verify()

    def test_archived_policy_must_match_trusted_policy(self):
        self.write_export(self.setup_archives())
        trusted = replace_policy(self.documents[POLICY], RELEASE_QUALIFIED=True)
        with self.assertRaisesRegex(ValueError, "differs from the trusted policy"):
            verify_export(self.out, trusted_policy=trusted)

    def test_policy_release_must_be_rc4(self):
        self.documents[POLICY] = replace_policy(self.documents[POLICY], release="v0.3.1-RC3")
        with self.assertRaisesRegex(ValueError, "not the v0.3.1-RC4 policy"):
            self.setup_archives()

    def test_failed_hopf_numerical_log_is_rejected(self):
        self.numerical_entries[HOPF_LOG] = b"Ran 9 tests in 2.8s\n\nFAILED (failures=1)\n"
        with self.assertRaisesRegex(ValueError, "does not record a passing run"):
            self.setup_archives()

    def test_short_hopf_numerical_log_is_rejected(self):
        self.numerical_entries[HOPF_LOG] = b"Ran 3 tests in 0.1s\n\nOK\n"
        with self.assertRaisesRegex(ValueError, "does not cover the registered regressions"):
            self.setup_archives()

    def test_missing_required_extra_is_rejected(self):
        ledger = self.setup_archives()
        del self.documents[".archive/claude-artifacts-rc4-t012/README.md"]
        self.source = archive(self.out, "SOURCE", self.documents)
        ledger["archive_content_digests"]["SOURCE"] = self.source["sha256"]
        self.write_export(ledger)
        with self.assertRaisesRegex(ValueError, "lacks required RC4 documents"):
            self.verify()


class HopfEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.raw = (ROOT / HOPF_REVIEW).read_bytes()

    def test_review_rows_parse_with_frozen_open_items(self):
        records = hopf_evidence(self.raw)
        self.assertEqual(list(records), list(HOPF_IDS))
        self.assertEqual(records["RC4-H11"]["status"], "PROVED")
        self.assertEqual(records["RC4-H12"]["status"], "UNRESOLVED")

    def test_promoting_unresolved_item_is_rejected(self):
        raw = re.sub(rb"(\| RC4-H12 \|[^|]*\|) UNRESOLVED \|", rb"\1 PROVED |", self.raw)
        with self.assertRaisesRegex(ValueError, "promotes an open item: RC4-H12"):
            hopf_evidence(raw)

    def test_fold_claim_is_rejected(self):
        raw = re.sub(rb"(\| RC4-H06 \|[^|]*\|) NOT_PROVED \|", rb"\1 PROVED |", self.raw)
        with self.assertRaisesRegex(ValueError, "promotes an open item: RC4-H06"):
            hopf_evidence(raw)

    def test_missing_row_is_rejected(self):
        raw = re.sub(rb"(?m)^\| RC4-H07 \|.*\n", b"", self.raw)
        with self.assertRaisesRegex(ValueError, r"missing=\['RC4-H07'\]"):
            hopf_evidence(raw)

    def test_unknown_status_is_rejected(self):
        raw = re.sub(rb"(\| RC4-H03 \|[^|]*\|) PROVED \|", rb"\1 PASS |", self.raw)
        with self.assertRaisesRegex(ValueError, "Invalid RC4 Hopf evidence status"):
            hopf_evidence(raw)

    def test_registry_must_keep_t012_obligations(self):
        registry = parse((ROOT / REGISTRY).read_bytes())
        for entry in registry["theorems"]:
            if entry["id"] == "SST_T012":
                entry["unresolved_obligations"] = []
        with self.assertRaisesRegex(ValueError, "must retain its unresolved"):
            t012_obligations(json_bytes(registry))


class RC4IsolationTests(unittest.TestCase):
    def test_rc4_names_do_not_collide_with_rc3_artifacts(self):
        self.assertNotEqual(VERSION, export_rc3.VERSION)
        self.assertNotEqual(ACCEPTANCE, export_rc3.ACCEPTANCE)
        self.assertNotEqual(RC4_REPORT, export_rc3.RC3_REPORT)
        self.assertNotEqual(REVIEW, export_rc3.REVIEW)
        self.assertTrue({WORKBENCH_BEFORE, WORKBENCH_AFTER}.isdisjoint(
            {export_rc3.WORKBENCH_BEFORE, export_rc3.WORKBENCH_AFTER}))
        self.assertTrue(set(PYTHON_LOGS.values()).isdisjoint(export_rc3.PYTHON_LOGS.values()))

    def test_ci_and_dependency_locks_are_bound(self):
        for name in (".github/workflows/certification.yml", "lean-toolchain", "lakefile.toml",
                     "lake-manifest.json", REGISTRY, POLICY):
            self.assertIn(name, BOUND_DOCUMENTS)

    def test_workbench_before_snapshot_is_written_once(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / WORKBENCH_BEFORE
            record_workbench_before(path, snapshot=lambda: {"location": {"expected": 0}})
            self.assertEqual(parse(path.read_bytes()), {"location": {"expected": 0}})
            with self.assertRaises(FileExistsError):
                record_workbench_before(path, snapshot=lambda: {})


if __name__ == "__main__":
    unittest.main()
