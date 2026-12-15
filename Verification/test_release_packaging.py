"""Regression tests for the unified SST-Lean release packaging."""

import io
from math import pi
import stat
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile, ZipInfo

from release_archive import (MANIFEST, check_names, extract_files, json_bytes, member, read_zip, verify_artifact,
                             write_artifact)
from release_pipeline import check_version_change, check_version_sequence, version_parts
from release_publish import (RC7_STORY5_LEDGER, STORY3_CLOSURE_LEDGER, STORY3_LEDGER, check_cpu_result,
                             rc7_story5_evidence, story3_evidence, verify_acceptance)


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


if __name__ == "__main__":
    unittest.main()
