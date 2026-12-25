"""Regression tests for the unified SST-Lean release packaging."""

import io
from math import pi
import shutil
import stat
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile, ZipInfo

from certify import ROOT
from export_rc3 import parse
from release_archive import (MANIFEST, check_names, extract_files, json_bytes, member, read_zip, verify_artifact,
                             write_artifact)
from release_pipeline import check_version_change, check_version_sequence, version_parts
from release_policy import load_policy, qualification, verify_obligation_statuses, verify_release_claims
from release_publish import (INDEX, RC7_STORY5_LEDGER, STORY3_CLOSURE_LEDGER, STORY3_LEDGER, SUMS,
                             check_cpu_result, check_release, directory_hashes, rc7_story5_evidence,
                             story3_evidence, verify_acceptance)


class ReleasePackagingTests(unittest.TestCase):
    def test_paths_reject_cross_platform_collisions(self):
        for names in (["Foo/a", "foo/A"], ["Foo/a", "foo/b"], ["../git"], ["C:/a"],
                      ["x\u0000y"], ["x/CON.txt"], ["x", "x/y"], ["a."]):
            with self.subTest(names=names), self.assertRaises(ValueError):
                check_names(names)

    def test_zip_rejects_symbolic_links(self):
        entry = ZipInfo("linked")
        entry.external_attr = (stat.S_IFLNK | 0o777) << 16
        buffer = io.BytesIO()
        with ZipFile(buffer, "w") as archive:
            archive.writestr(entry, "../other")
        with self.assertRaisesRegex(ValueError, "Non-regular"):
            read_zip(buffer.getvalue())

    def test_line_endings_cannot_replace_exact_byte_hashes(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "original.zip"
            members = {"SST.lean": member(b"import X\r\n", "source", "v0.3.1-RC6.2")}
            write_artifact(path, "v0.3.1-RC6.2", "SOURCE", members)
            data = read_zip(path)
            data["SST.lean"] = b"import X\n"
            tampered = io.BytesIO()
            with ZipFile(tampered, "w") as archive:
                for name, raw in data.items():
                    archive.writestr(name, raw)
            with self.assertRaisesRegex(ValueError, "differs from the manifest"):
                verify_artifact(tampered.getvalue())

    def test_manifest_cannot_cover_itself(self):
        with TemporaryDirectory() as temp:
            with self.assertRaisesRegex(ValueError, "cannot include itself"):
                write_artifact(Path(temp) / "archive.zip", "candidate", "SOURCE",
                               {MANIFEST: member(b"{}", "source", "candidate")})

    def test_isolation_refuses_existing_destination(self):
        with TemporaryDirectory() as temp:
            with self.assertRaises(FileExistsError):
                extract_files({"SST.lean": b""}, Path(temp))

    def test_version_fingerprints_are_enforced(self):
        self.assertEqual(version_parts("v0.3.1-RC6.3-r1")[-1], "packaging")
        self.assertEqual(version_parts("v0.3.1-RC6.3-cert2")[-1], "certification")
        self.assertEqual(version_parts("v0.3.1-RC7")[-1], "mathematical")
        check_version_change("packaging", "same", "same")
        check_version_change("certification", "same", "same")
        check_version_change("mathematical", "first", "second")
        for kind, a, b in (("packaging", "a", "b"), ("certification", "a", "b"), ("mathematical", "a", "a")):
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                check_version_change(kind, a, b)

    def test_forged_science_flags_rejected(self):
        status = {name: "PASS" for name in ("ARCHIVE_INTEGRITY", "SOURCE_INTEGRITY", "ISOLATED_PYTHON_REGRESSIONS",
                                           "LEAN_BUILD", "KERNEL_REPLAY", "AXIOM_AUDIT", "REGISTRY_AUDIT",
                                           "NUMERICAL_VALIDATION")}
        record = {"release": "example", "scope": "test", **status, "WORKING_BASELINE_ACCEPTED": True,
                  "RELEASE_QUALIFIED": False, "SCIENTIFIC_VALIDATION": "NOT_RUN", "EULERBRIDGE_VERIFICATION": "NOT_RUN",
                  "UPSTREAM_COMPARATOR": "NOT_RUN", "offline_reconstruction": "NOT_RUN",
                  "scientific_status": "EXPLORATORY_NOT_CERTIFIED", "gates": {gate: {"status": "NOT_RUN"}
                    for gate in ("G7", "G8", "G9")}}
        verify_acceptance(record, "example", [], "test")
        for name, value in (("RELEASE_QUALIFIED", True), ("SCIENTIFIC_VALIDATION", "PASS"),
                            ("EULERBRIDGE_VERIFICATION", "PASS"), ("KERNEL_REPLAY", "NOT_RUN")):
            with self.subTest(name=name), self.assertRaises(ValueError):
                verify_acceptance({**record, name: value}, "example", [], "test")

    def policy(self, release):
        root = Path(__file__).resolve().parents[1]
        files = {
            "Integration/ReleasePolicies/v0.3.x.json":
                (root / "Integration/ReleasePolicies/v0.3.x.json").read_bytes(),
            "Integration/ReleasePolicies/v0.4.0.json":
                (root / "Integration/ReleasePolicies/v0.4.0.json").read_bytes(),
        }
        return load_policy(files, release)

    def test_v03_defers_scientific_gates_without_changing_execution(self):
        policy = self.policy("v0.3.1-RC8")
        executions = {key: "PASS" if key in {f"G{i}" for i in range(7)} else "NOT_RUN"
                      for key in policy["obligations"]}
        result = qualification(policy, executions, {key: "PASS" for key in policy["mandatory_release_checks"]})
        self.assertTrue(result["formal_release_qualified"])
        for key in ("G7", "G8", "G9", "INTEL_ARC_GPU", "NVIDIA_CUDA",
                    "CPP_REFERENCE_PARITY", "EULERBRIDGE_VERIFICATION"):
            self.assertEqual(result["obligations"][key]["execution_status"], "NOT_RUN")
            self.assertEqual(result["obligations"][key]["release_requirement"], "DEFERRED")
            self.assertEqual(result["obligations"][key]["deferred_target_version"], "v0.4.0")
        verify_obligation_statuses(result["obligations"], policy)

    def test_missing_formal_gate_or_release_check_blocks_v03(self):
        policy = self.policy("v0.3.1-RC8")
        executions = {key: "PASS" for key in policy["obligations"]}
        checks = {key: "PASS" for key in policy["mandatory_release_checks"]}
        executions["G4"] = "NOT_RUN"
        checks["LINUX_CERTIFICATION"] = "FAIL"
        result = qualification(policy, executions, checks)
        self.assertFalse(result["formal_release_qualified"])
        self.assertIn("G4", result["blockers"])
        self.assertIn("CHECK:LINUX_CERTIFICATION", result["blockers"])

    def test_not_run_never_satisfies_a_required_obligation(self):
        policy = self.policy("v0.3.1-RC8")
        executions = {key: "PASS" for key in policy["obligations"]}
        executions["G2"] = "NOT_RUN"
        result = qualification(policy, executions, {key: "PASS" for key in policy["mandatory_release_checks"]})
        self.assertIn("G2", result["blockers"])
        self.assertEqual(result["obligations"]["G2"]["execution_status"], "NOT_RUN")
        self.assertEqual(result["obligations"]["G7"]["execution_status"], "PASS")

    def test_v04_requires_applicable_deferred_validation(self):
        policy = self.policy("v0.4.0-RC1")
        executions = {key: "PASS" if key in {f"G{i}" for i in range(7)} else "NOT_RUN"
                      for key in policy["obligations"]}
        result = qualification(policy, executions, {key: "PASS" for key in policy["mandatory_release_checks"]})
        self.assertFalse(result["formal_release_qualified"])
        for key in ("G7", "G8", "G9", "INTEL_ARC_GPU", "NVIDIA_CUDA",
                    "CPP_REFERENCE_PARITY", "EULERBRIDGE_VERIFICATION"):
            self.assertIn(key, result["blockers"])

    def test_formal_qualification_cannot_promote_physical_closure(self):
        record = {
            "FORMAL_RELEASE_QUALIFIED": True,
            "FORMAL_MATHEMATICAL_STATUS": "KERNEL_CERTIFIED",
            "SCIENTIFIC_STATUS": "EXPLORATORY_NOT_CERTIFIED",
            "SCIENTIFIC_RELEASE_QUALIFIED": False,
            "PHYSICAL_CLOSURE": "UNRESOLVED",
            "RELEASE_QUALIFIED": False,
        }
        verify_release_claims(record, True)
        with self.assertRaisesRegex(ValueError, "cannot promote"):
            verify_release_claims({**record, "PHYSICAL_CLOSURE": "CLOSED"}, True)
        with self.assertRaisesRegex(ValueError, "cannot promote"):
            verify_release_claims({**record, "RELEASE_QUALIFIED": True}, True)

    def test_release_sequence(self):
        check_version_sequence("v0.3.1-RC6.2", "v0.3.1-RC6.1")
        check_version_sequence("v0.3.1-RC6.2-cert2", "v0.3.1-RC6.2-r1")
        self.assertEqual(version_parts("v0.3.1-RC6.3.1")[-1], "mathematical")
        check_version_sequence("v0.3.1-RC6.3.1", "v0.3.1-RC6.3")
        check_version_sequence("v0.3.1-RC6.4", "v0.3.1-RC6.3.1")
        for version, parent in (("RC6.1", "RC6.2"), ("RC6.3-r1", "RC6.2"), ("RC6.2-r1", "RC6.2-r2"),
                                ("RC6.3", "RC6.3.1"), ("RC6.3-r1", "RC6.3.1")):
            with self.subTest(version=version, parent=parent), self.assertRaises(ValueError):
                check_version_sequence("v0.3.1-" + version, "v0.3.1-" + parent)

    def test_story3_closure_requires_kernel_endpoint_per_platform(self):
        closure = "SST.FiniteCore.rubanTubularSmoothDiffeomorphism_exists"
        ledger = {"family": "SST_T036", "proof_endpoints": {"B5": [closure]}, "open": []}
        partial = {STORY3_LEDGER: json_bytes({**ledger, "mathematical_acceptance": "PARTIAL"})}
        source = {**partial, STORY3_CLOSURE_LEDGER: json_bytes({**ledger, "mathematical_acceptance": "ACCEPTED"})}
        family = {"id": "SST_T036", "kernel_checked": "KERNEL_CHECKED",
                  "declarations": [{"name": closure, "axioms": ["propext", "Classical.choice", "Quot.sound"]}]}
        good = {"theorems": [family]}
        self.assertEqual(story3_evidence(partial, {"Windows": good})["status"], "PARTIAL")
        self.assertEqual(story3_evidence(source, {"Windows": good, "Linux": good})["status"], "ACCEPTED")
        with self.assertRaisesRegex(ValueError, "Linux certificate is missing"):
            story3_evidence(source, {"Windows": good, "Linux": {"theorems": []}})

    def test_rc7_story5_acceptance_requires_both_hosts_and_closed_obligations(self):
        name = "SST.FiniteCore.rubanFiniteCoreOmegaRotatedGlobal_eq"
        ledger = {"family": "SST_T036", "proof_endpoints": {"V7": [name]},
                  "mathematical_acceptance": "ACCEPTED", "open": []}
        report = {"theorems": [{"id": "SST_T036", "kernel_checked": "KERNEL_CHECKED",
                               "declarations": [{"name": name, "axioms": []}]}]}
        source = {RC7_STORY5_LEDGER: json_bytes(ledger)}
        self.assertEqual(rc7_story5_evidence(source, {"Linux": report, "Windows": report})["status"],
                         "ACCEPTED")
        with self.assertRaisesRegex(ValueError, "Windows/Linux"):
            rc7_story5_evidence(source, {"Linux": report})
        with self.assertRaisesRegex(ValueError, "closed mathematical obligations"):
            rc7_story5_evidence({RC7_STORY5_LEDGER: json_bytes({**ledger, "open": ["V7"]})},
                                {"Linux": report, "Windows": report})

    def test_hopf_cpu_reference_checks_orientation_and_outer_boundary(self):
        record = {"limit": 4 * pi, "outer_boundary": 0.0, "jacobian_integral": -4 * pi,
                  "orientation_reversed_jacobian_integral": 4 * pi}
        check_cpu_result("hopf", record)
        for field in ("outer_boundary", "jacobian_integral"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                check_cpu_result("hopf", {**record, field: 4 * pi})

    def _copy_release(self, slug, temp):
        src = ROOT / "Releases/v0.3.1" / slug
        if not src.is_dir():
            self.skipTest(f"Historical release folder not present in isolated checkout: {slug}")
        dst = Path(temp) / slug
        shutil.copytree(src, dst)
        return dst

    def test_historical_release_directories_verify_and_reject_tampering(self):
        cases = (
            ("RC6.3", None, False),
            ("RC6.4", None, False),
            ("RC6.5.2", None, False),
            ("RC7", None, False),
            ("RC8", "historical_research_package_promoted", True),
            ("RC10", "historical_research_package_linux_only", True),
        )
        for slug, expected_mode, expect_residuals in cases:
            with self.subTest(release=slug):
                src = ROOT / "Releases/v0.3.1" / slug
                if not src.is_dir():
                    self.skipTest(f"Historical release folder not present in isolated checkout: {slug}")
                result = check_release(src)
                self.assertEqual(result.get("verification_mode"), expected_mode)
                self.assertEqual(bool(result.get("packaging_residuals")), expect_residuals)
                if slug == "RC10":
                    self.assertTrue(any("REVIEW archive" in msg for msg in result["packaging_residuals"]))

    def test_historical_releases_reject_modified_archive_bytes_and_forged_index(self):
        for slug in ("RC6.5.2", "RC8", "RC10"):
            with self.subTest(release=slug, mode="tampered_zip_bytes"), TemporaryDirectory() as temp:
                dst = self._copy_release(slug, temp)
                source_zip = dst / f"SST-Lean_v0.3.1-{slug}_SOURCE.zip"
                raw = bytearray(source_zip.read_bytes())
                raw[-1] ^= 0xFF
                source_zip.write_bytes(bytes(raw))
                with self.assertRaises(ValueError):
                    check_release(dst)
                # Even if SHA256SUMS.txt is recomputed, the verifier must still reject tampered archive bytes.
                (dst / SUMS).write_bytes(directory_hashes(dst))
                with self.assertRaises(Exception):
                    check_release(dst)

            with self.subTest(release=slug, mode="forged_index_fields"), TemporaryDirectory() as temp:
                dst = self._copy_release(slug, temp)
                idx_path = dst / INDEX
                idx = parse(idx_path.read_bytes())
                idx["source_sha256"] = "0" * 64
                idx_path.write_bytes(json_bytes(idx))
                (dst / SUMS).write_bytes(directory_hashes(dst))
                with self.assertRaises(ValueError):
                    check_release(dst)

            if slug in ("RC8", "RC10"):
                with self.subTest(release=slug, mode="forged_baseline_upgrade"), TemporaryDirectory() as temp:
                    dst = self._copy_release(slug, temp)
                    idx_path = dst / INDEX
                    idx = parse(idx_path.read_bytes())
                    idx["WORKING_BASELINE_ACCEPTED"] = True
                    idx_path.write_bytes(json_bytes(idx))
                    (dst / SUMS).write_bytes(directory_hashes(dst))
                    with self.assertRaises(ValueError):
                        check_release(dst)

                with self.subTest(release=slug, mode="forged_archive_hash"), TemporaryDirectory() as temp:
                    dst = self._copy_release(slug, temp)
                    idx_path = dst / INDEX
                    idx = parse(idx_path.read_bytes())
                    idx["archives"]["REVIEW"]["sha256"] = "f" * 64
                    idx_path.write_bytes(json_bytes(idx))
                    (dst / SUMS).write_bytes(directory_hashes(dst))
                    with self.assertRaises(ValueError):
                        check_release(dst)


if __name__ == "__main__":
    unittest.main()
