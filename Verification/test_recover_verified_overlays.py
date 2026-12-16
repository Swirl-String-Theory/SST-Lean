import unittest

from recover_verified_overlays import (
    INTRINSIC_DECL, NATIVE_DECL, configuration_delta, expected_entry, expected_registry,
)


class RecoveryTests(unittest.TestCase):
    def test_entry_preserves_parent_imports(self):
        parent = b"import SST.FiniteCore.RubanTwistedRibbon\nimport SST.FiniteCore.RubanLinking\n"
        added = b"import SST.FiniteCore.RubanIntrinsicTwist\n"
        self.assertIn(added, expected_entry(parent))
        self.assertEqual(expected_entry(parent).replace(added, b""), parent)

    def test_unrecognized_entry_is_refused(self):
        with self.assertRaises(ValueError):
            expected_entry(b"import SST.FiniteCore.RubanLinking\n")

    def test_registry_preserves_rc7_endpoints_and_metadata(self):
        native = {
            "id": "SST_T036", "declarations": ["existing"], "declaration_kinds": {"existing": "identity"},
            "scope": "existing scope",
        }
        unrelated = {"id": "SST_T049", "declarations": ["other"]}
        receipt = {
            "id": "SST_T054", "declarations": [{"name": INTRINSIC_DECL}],
            "formal_verification_execution": "PASS", "kernel_checked": "KERNEL_CHECKED",
        }
        registry = expected_registry({"theorems": [native, unrelated]}, receipt)
        self.assertEqual(registry["theorems"], [
            {
                "id": "SST_T036", "declarations": ["existing", NATIVE_DECL],
                "declaration_kinds": {"existing": "identity", NATIVE_DECL: "substantive_proof"},
                "scope": "existing scope",
            },
            unrelated,
            {"id": "SST_T054", "declarations": [INTRINSIC_DECL]},
        ])

    def test_only_package_version_may_differ(self):
        parent = b'name = "SSTLean"\nversion = "0.3.1-RC7"\n'
        live = b'name = "SSTLean"\nversion = "0.3.1"\n'
        self.assertEqual(configuration_delta(parent, live), {"RC7": "0.3.1-RC7", "live": "0.3.1"})
        with self.assertRaises(ValueError):
            configuration_delta(parent, live + b'defaultTargets = []\n')


if __name__ == "__main__":
    unittest.main()
