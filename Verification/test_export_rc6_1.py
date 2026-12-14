"""Regressions for the historical fixture allowlist in the RC6.1 review pack."""

import unittest

from export_rc6_1_review_archive import HISTORICAL_FIXTURES, ROOT, check_fixtures


class ReviewFixturesTests(unittest.TestCase):
    def setUp(self):
        self.fixtures = {name: (ROOT / name).read_bytes() for name in HISTORICAL_FIXTURES}

    def test_exact_frozen_fixtures(self):
        check_fixtures(self.fixtures)

    def test_missing_fixture_is_rejected(self):
        del self.fixtures[next(iter(self.fixtures))]
        with self.assertRaisesRegex(ValueError, "exactly the frozen RC4"):
            check_fixtures(self.fixtures)

    def test_extra_historical_file_is_rejected(self):
        self.fixtures[".archive/unrelated.txt"] = b"historical evidence"
        with self.assertRaisesRegex(ValueError, "exactly the frozen RC4"):
            check_fixtures(self.fixtures)
