"""Regressions for the RC6 qualification policy and filtered source inventory."""

import unittest

from export_rc6 import POLICY, ROOT, check_policy, read, scientific_sources


class RC6ExportTests(unittest.TestCase):
    def test_release_flag_stays_false(self):
        policy = read(ROOT / POLICY)
        check_policy(policy)
        policy["RELEASE_QUALIFIED"] = True
        with self.assertRaisesRegex(ValueError, "release flag"):
            check_policy(policy)

    def test_missing_required_obligation_is_rejected(self):
        policy = read(ROOT / POLICY)
        del policy["requirements"]["RC6-T012-E"]
        with self.assertRaisesRegex(ValueError, "requirement IDs"):
            check_policy(policy)

    def test_filter_preserves_raw_hashes_without_mutating_snapshot(self):
        raw = {"root": {"sha256_manifest": {"sub\\field.py": "one", "__pycache__\\field.pyc": "two",
                                             ".lake\\Mathematics.lean": "three", "report.tmp": "four"}}}
        self.assertEqual(scientific_sources(raw), {"root": {"sub/field.py": "one"}})
        self.assertEqual(len(raw["root"]["sha256_manifest"]), 4)
