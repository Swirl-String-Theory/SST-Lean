import re
import unittest

from certify import ROOT, constructive_euler_axioms


class ConstructiveEulerWitnessAuditTests(unittest.TestCase):
    def setUp(self):
        source = (ROOT / "Verification/ConstructiveEulerWitness.lean").read_text(encoding="utf-8")
        endpoints = re.findall(r"^#print axioms (\w+)$", source, re.MULTILINE)
        self.output = "\n".join(
            f"'SST.Verification.ConstructiveEulerWitness.{name}' depends on axioms: "
            "[propext,\n Classical.choice,\n Quot.sound]"
            for name in endpoints
        )

    def test_accepts_complete_multiline_axiom_audit(self):
        self.assertIn("axisymmetric_gradShafranov_lamb_is_gradient", constructive_euler_axioms(self.output))

    def test_rejects_missing_endpoint(self):
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            constructive_euler_axioms(self.output.split("Quot.sound]", 1)[1])

    def test_rejects_proof_placeholder(self):
        with self.assertRaisesRegex(ValueError, "unapproved axiom"):
            constructive_euler_axioms(self.output.replace("propext", "sorryAx", 1))
