"""Run external G8 suite v0.1.0 against its pinned Workbench reference."""
import argparse
from decimal import Decimal
import hashlib
import json
import math
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SUITE = ROOT / "Integration/WorkbenchParityCases.json"


def digest(data):
    return hashlib.sha256(data.replace(b"\r\n", b"\n")).hexdigest()


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args])


def lean_number(value):
    num, den = value.as_integer_ratio()
    return f"(({num} : ℝ) / {den})"


def evaluate(case):
    values = {k: v["value"] for k, v in case["inputs"].items()}
    q = {k: lean_number(v) for k, v in values.items()}
    f = {k: float(v) for k, v in values.items()}
    if case["id"] == "G8-WB-001":
        return (2 * math.pi * f["r_c"] * f["v_star"],
                f"2 * Real.pi * {q['r_c']} * {q['v_star']}", "")
    if case["id"] == "G8-WB-002":
        return (f["rho_ref"] * f["v_star"]**2 / (2 * f["c"]**2),
                f"SST.massEquivalentDensity ({q['rho_ref']} * {q['v_star']} ^ 2 / 2) {q['c']}",
                "unfold SST.massEquivalentDensity")
    if case["id"] == "G8-WB-003":
        return (f["m_e"] * f["c"]**2 / (2 * math.pi * f["v_star"]**2 * f["r_c"]**3),
                f"SST.hornDensity {q['m_e']} {q['v_star']} {q['r_c']} {q['c']}",
                "unfold SST.hornDensity SST.hornFactor")
    raise ValueError(f"Unknown G8 case {case['id']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbench", type=Path)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    suite = json.loads(SUITE.read_bytes(), parse_float=Decimal, parse_int=Decimal)
    pin = json.loads((ROOT / "Integration/WorkbenchMapping.json").read_bytes())[suite["source"]]
    raw = git(args.workbench, "show", pin["source_commit"] + ":" + pin["source_path"])
    if digest(raw) != pin["sha256_lf"]:
        raise ValueError("Workbench source does not match the recorded pin")
    cases = suite["cases"]
    if suite["suite_version"] != "0.1.0" or [c["id"] for c in cases] != [
            "G8-WB-001", "G8-WB-002", "G8-WB-003"]:
        raise ValueError("Unexpected parity suite")
    proofs = ["import SST", "import Mathlib.Analysis.Real.Pi.Bounds",
              "private theorem within {x ref tol : ℝ} (lo : ref - tol ≤ x) (hi : x ≤ ref + tol) :",
              "    |x - ref| ≤ tol := abs_le.mpr ⟨by linarith, by linarith⟩"]
    results = []
    for case in cases:
        expected = case["expected"]["value"]
        locator = case["source_locator"]
        row, = [s for s in raw.decode().splitlines() if s.startswith(f"- **{locator} · ")]
        exp = expected.adjusted()
        literal = f"{expected.scaleb(-exp)}\\times10^{{{exp}}}"
        if literal not in row:
            raise ValueError(f"Expected benchmark missing at {locator}")
        tolerance = case["absolute_tolerance"] + case["relative_tolerance"] * abs(expected)
        observed, expr, unfold = evaluate(case)
        error = abs(Decimal.from_float(observed) - expected)
        proofs += [f"-- {case['id']}", f"example : |({expr}) - {lean_number(expected)}| ≤ {lean_number(tolerance)} := by"]
        if unfold:
            proofs.append("  " + unfold)
        proofs.append("  apply within")
        for direction in ("le_div_iff₀", "div_le_iff₀"):
            proofs.append("  · " + (f"apply ({direction} (by positivity)).2\n    "
                                    if case["id"] == "G8-WB-003" else "") +
                          "norm_num")
            if case["id"] != "G8-WB-002":
                proofs.append("    linarith only [Real.pi_gt_d20, Real.pi_lt_d20]")
        results.append(dict(id=case["id"], locator=locator, inputs=case["inputs"],
                            unit=case["expected"]["unit"], reference=str(expected),
                            observed_binary64=observed, absolute_error=str(error),
                            tolerance=str(tolerance), numeric_pass=error <= tolerance))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Parity.lean"
        path.write_text("\n".join(proofs) + "\n", encoding="utf-8")
        lean = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], cwd=ROOT)
    passed = lean.returncode == 0 and all(r["numeric_pass"] for r in results)
    report = dict(gate="G8", status="PASS" if passed else "FAIL", suite_version=suite["suite_version"],
                  suite_sha256_lf=digest(SUITE.read_bytes()), workbench=pin, host=platform.node(),
                  lean_base_commit=git(ROOT, "rev-parse", "HEAD").decode().strip(),
                  lean_source_sha256_lf={p.as_posix():digest((ROOT/p).read_bytes()) for p in
                    (Path("SST/Vorticity/Circulation.lean"), Path("SST/ElectronClosure/HornMass.lean"))},
                  lean_exact_bounds_exit_code=lean.returncode, cases=results)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2, default=str) + "\n", encoding="utf-8")
    print(report["status"], args.report)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
