"""Package the RC6 formal integrity tranche and verify its three evidence archives."""

import argparse
from pathlib import Path, PurePosixPath
import re
from zipfile import BadZipFile, ZipFile

from certification_report import validate_report
from certify import ROOT, local_hashes, normalized
from export_rc3 import (json_bytes, parse, read, sha, test_log_count,
                        verify_members, workbench_snapshot)
from export_rc4 import archive, snapshot_digest, source_entries, source_hashes
from export_rc5 import verify_certificate as verify_hopf_certificate


VERSION = "SST-Lean_v0.3.1-RC6"
CATEGORIES = ("SOURCE", "CERTIFICATION_EVIDENCE", "NUMERICAL_EVIDENCE")
POLICY = "Integration/ReleaseAcceptance_v0.3.1-RC6.json"
OLD_POLICY = "Integration/ReleaseAcceptance_v0.3.1.json"
CLASSIFICATION = "Integration/FormalIntegrityClassification_v0.3.1-rc6.md"
LEDGER = "Integration/T012_SubObligations_v0.3.1-rc6.md"
AUDIT = "Research/EulerReuse/"
AUDIT_FILES = ("EULER_REUSE_AUDIT.md", "EULER_DEPENDENCY_MAP.json",
               "EULER_PROOF_OBLIGATION_MATRIX.json", "GAUSS_HOMOTOPY_PROOF_PLAN.md")
REPORTS = {p: f"rc6-{p}.json" for p in ("windows", "linux")}
BASELINE = "rc5-linux-fresh-baseline.json"
HISTORICAL = "rc5-t012-hopf-integral-final.json"
ACCEPTANCE = "RC6_ACCEPTANCE.json"
RC4_LEDGER_SHA = "86e51220affc82f2c05845a2d80d8b6456e60514f89314e120f795ca26d9c2ab"
RC5_SOURCE_SHA = "486fc31faef4ca3eea3b7646df28dbc1101555b3f6b53f0983947390e40b33ed"
RC5_CERT_SHA = "e8726459e6345b85f77e4f324d16f130d3b71d344cb81707fc46668374f1b7ca"
RC5_HOPF_NUMERICAL = "rc5-hopf-integral-numerical.json"
RC5_HOPF_NUMERICAL_SHA = "abf81032096640dcdfc92b2e77719bdc556c45ab96655d3786c0773a25311787"
OBLIGATIONS = {"RC6-BASELINE", "RC6-T012-A-D", "RC6-T012-E", "RC6-CLASSIFICATION", "RC6-LINUX",
               "RC6-EULER-BRIDGE", "RC6-GAUSS-PLAN", "RC6-G7", "RC6-G8", "RC6-G9"}
RUBAN_EMBEDDING_WORDING = {
    "Analytic embeddedness, outward torus-normal orthogonality, integrated twist, and reach bounds on 0.150≤b≤0.156":
        "Construct the embedded periodic curve and smooth tubular chart from the analytic parametrization, "
        "and prove outward torus-normal orthogonality, integrated twist, and reach bounds on 0.150≤b≤0.156",
}
EXCLUDE = {"__pycache__", ".lake", ".git", ".venv", ".tmp", ".pytest_cache", ".mypy_cache"}
SCIENTIFIC_TYPES = {".lean", ".py", ".md", ".json", ".toml", ".csv", ".xyz", ".npz", ".npy",
                    ".yaml", ".yml", ".txt", ".tex", ".stl", ".vtk", ".vtp", ".mot", ".geo"}


def scientific_sources(snapshot):
    result = {}
    for location, record in snapshot.items():
        retained = {}
        for name, digest in record["sha256_manifest"].items():
            path = PurePosixPath(name.replace("\\", "/"))
            if not EXCLUDE.intersection(path.parts) and path.suffix.lower() in SCIENTIFIC_TYPES:
                retained[path.as_posix()] = digest
        result[location] = retained
    return result


def check_policy(policy):
    baseline = policy["historical_baseline"]
    if (policy["release"] != "v0.3.1-RC6" or policy["RELEASE_QUALIFIED"] is not False
            or baseline != {"release": "v0.3.1-RC5", "theorem_families": 53,
                             "registered_declarations": 662, "source_sha256": RC5_SOURCE_SHA,
                             "certificate_sha256": RC5_CERT_SHA}):
        raise ValueError("Invalid RC6 scope, release flag or baseline")
    rules = policy["requirements"]
    if rules.keys() != OBLIGATIONS or any(
        rule["required"] is not (key not in {"RC6-G8", "RC6-G9"}) or not rule["closure_evidence"].strip()
        for key, rule in rules.items()
    ):
        raise ValueError("RC6 requirement IDs or qualification rules differ")
    if policy["scientific_status"] != "EXPLORATORY / NOT CERTIFIED" or policy["inherited_requirements"] != OLD_POLICY:
        raise ValueError("Invalid RC6 scientific status or inherited policy")


def check_current_certificate(report, source, platform):
    validate_report(report)
    verify_hopf_certificate(report)
    inventory = report["environment_coverage"]
    counts = report["formal_integrity_counts"]
    observed_os = {"windows": "windows", "linux": "linux"}[platform]
    toolchain = report["toolchain"]
    if (report["schema_version"] != 2 or observed_os not in toolchain["lean_version_output"].lower()
            or toolchain["lean_version"] != "4.34.0-rc2"
            or toolchain["mathlib_commit"] != "85e3a25e006c35636f0e53b0e9296caca2685bc0"
            or counts["registered_declarations"] != 664 or counts["UNCLASSIFIED"] != 0
            or counts["unresolved_obligation_entries"] != 73 or len(report["theorems"]) != 53
            or any(inventory[key] for key in ("unregistered_public_theorems", "unsafe_declarations",
                                               "stale_exclusions", "wrong_module_exclusions"))
            or inventory["registered_public_count"] != 664):
        raise ValueError(f"Incomplete RC6 kernel, inventory or toolchain evidence: {platform}")
    if report["local_sha256_lf"] != {name: sha(source[name]) for name in report["local_sha256_lf"]}:
        raise ValueError(f"RC6 source differs from {platform} certificate")


def acceptance(source, evidence):
    policy = parse(source[POLICY])
    check_policy(policy)
    old = parse(source[OLD_POLICY])["qualification"]["requirements"]
    rc4 = evidence["RC4_ACCEPTANCE.json"]
    if sha(rc4) != RC4_LEDGER_SHA:
        raise ValueError("Historical RC4 requirement evidence differs")
    requirements = parse(rc4)["requirements"]
    if requirements.keys() != old.keys():
        raise ValueError("Inherited requirement IDs differ")

    historical = evidence[HISTORICAL]
    if sha(historical) != RC5_CERT_SHA:
        raise ValueError("Historical RC5 certificate differs")
    baseline = parse(evidence[BASELINE])
    verify_hopf_certificate(baseline)
    if (baseline["local_sha256_lf"] != parse(historical)["local_sha256_lf"]
            or baseline["formal_integrity_counts"]["registered_declarations"] != 662
            or len(baseline["theorems"]) != 53 or "linux" not in baseline["toolchain"]["lean_version_output"]):
        raise ValueError("Fresh baseline does not replay the exact RC5 sources")
    current = {platform: parse(evidence[name]) for platform, name in REPORTS.items()}
    for platform, report in current.items():
        check_current_certificate(report, source, platform)
    win, linux = current["windows"], current["linux"]
    if (win["local_sha256_lf"] != linux["local_sha256_lf"] or win["kernel_modules"] != linux["kernel_modules"]
            or win["theorems"] != linux["theorems"] or linux["checks"]["cache_bootstrap"] != "PASS"):
        raise ValueError("Windows and Linux certification disagree or the Linux cache check is missing")
    historical_rows = {row["id"]: row for row in parse(historical)["theorems"]}
    current_rows = {row["id"]: row for row in linux["theorems"]}
    if historical_rows.keys() != current_rows.keys():
        raise ValueError("RC6 changed the historical theorem family set")
    for key, row in historical_rows.items():
        obligations = row.get("unresolved_obligations", [])
        if key == "SST_T036":
            obligations = [RUBAN_EMBEDDING_WORDING.get(item, item) for item in obligations]
        if (obligations != current_rows[key].get("unresolved_obligations", [])
                or not {d["name"] for d in row["declarations"]} <= {d["name"] for d in current_rows[key]["declarations"]}):
            raise ValueError(f"RC6 omitted a historical theorem or obligation in {key}")
    # Registry G0 checks the exact T012 sub-obligation partition before kernel replay.
    registry = parse(source["THEOREM_REGISTRY.json"])
    t012 = next(t for t in registry["theorems"] if t["id"] == "SST_T012")
    if ("SST.ThinTube.Hopf.hopfShift_degree_eq_neg_one" not in t012["declarations"]
            or t012["sub_obligations"][-1]["mathematical_status"] != "UNRESOLVED"):
        raise ValueError("T012 consistency result or T012-E missing")

    tests = {p: test_log_count(evidence[f"rc6-{p}.log"]) for p in REPORTS}
    if len(set(tests.values())) != 1 or not re.search(rb"Maximum resident set size \(kbytes\): [1-9]\d+",
                                                     evidence["rc6-linux.log"]):
        raise ValueError("Linux timing or cross-platform regressions are incomplete")
    workbench_sha = snapshot_digest(source, evidence)
    if parse(evidence["WORKBENCH_SCIENTIFIC_SOURCES.json"]) != scientific_sources(
        parse(evidence["rc4-workbench-after.json"])
    ):
        raise ValueError("Filtered inventory differs from the full verified Workbench manifest")

    bridge = parse(source[AUDIT + "EULER_DEPENDENCY_MAP.json"])["rc6_recheck"]
    for name, hashes in bridge["optional_bridge_sources"].items():
        if hashes["sha256_lf"] != sha(source[name]):
            raise ValueError(f"Audited bridge source differs: {name}")
    for outcome, marker in (("build", b"Build completed successfully"), ("kernel", b"replaying SSTEulerBridge")):
        if marker not in evidence[f"eulerbridge-{outcome}.log"]:
            raise ValueError(f"Missing EulerBridge {outcome} evidence")
    for name, axioms in bridge["bridge_axioms"].items():
        marker = f"'{name}' depends on axioms: [{', '.join(axioms)}]".encode()
        if marker not in evidence["eulerbridge-axioms.log"]:
            raise ValueError(f"Missing EulerBridge axiom observation for {name}")

    requirements.update({key: {"requirement": key, "status": "PASS", "evidence": note} for key, note in {
        "P2-ALL-PYTHON": "Matched passing RC6 Windows and WSL regression logs.",
        "P2-BASELINE-HASHES": "Frozen before and current read-only Workbench inventories match.",
        "P2-CERTIFIED-SOURCE": "All standard source digests match both RC6 certificates.",
        "P2-PINNED-TOOLS": "Complete Windows and Linux certification with pinned Lean and Mathlib.",
        "P2-SEPARATE-ARCHIVES": "Independently hashed source, certification and numerical archives.",
        "RC6-BASELINE": BASELINE,
        "RC6-T012-A-D": LEDGER,
        "RC6-CLASSIFICATION": CLASSIFICATION,
        "RC6-LINUX": REPORTS["linux"],
        "RC6-EULER-BRIDGE": AUDIT + "EULER_REUSE_AUDIT.md",
        "RC6-GAUSS-PLAN": AUDIT + "GAUSS_HOMOTOPY_PROOF_PLAN.md",
    }.items()})
    requirements["RC6-T012-E"] = {"requirement": "RC6-T012-E", "status": "UNRESOLVED", "evidence": LEDGER}
    for gate in ("G7", "G8", "G9"):
        ident = "RC6-" + gate
        requirements[ident] = {"requirement": ident, "status": linux["gates"][gate]["status"],
                               "evidence": policy["requirements"][ident]["closure_evidence"]}
    blockers = sorted(key for key, rule in (old | policy["requirements"]).items()
                      if rule["required"] and requirements[key]["status"] != "PASS")
    return {"release": VERSION, "RELEASE_QUALIFIED": not blockers, "blockers": blockers,
            "scientific_status": policy["scientific_status"], "requirements": requirements,
            "tests": tests, "workbench_before_after_sha256": workbench_sha,
            "gates": {p: report["gates"] for p, report in current.items()},
            "certificate_sha256": {p: sha(evidence[name]) for p, name in REPORTS.items()}}


def verify_export(out):
    index = read(out / "EXPORT_INDEX.json")
    if (index["release"] != VERSION or index["schema_version"] != 1
            or index["RELEASE_QUALIFIED"] is not False or index["archives"].keys() != set(CATEGORIES)):
        raise ValueError("Invalid RC6 export index or release flag")
    all_entries = {}
    for kind in CATEGORIES:
        record = index["archives"][kind]
        path = out / f"{VERSION}_{kind}.zip"
        digest = sha(path.read_bytes())
        if (record["file"] != path.name or digest != record["sha256"]
                or path.with_suffix(".zip.sha256").read_text(encoding="ascii").strip() != f"{digest}  {path.name}"):
            raise ValueError(f"Archive digest differs: {kind}")
        with ZipFile(path) as bundle:
            manifest = bundle.read("MANIFEST.json")
            if record["manifest_sha256"] != sha(manifest) or record["members"] != len(bundle.namelist()):
                raise ValueError(f"Archive manifest differs: {kind}")
            entries = parse(manifest)
            verify_members(bundle, entries)
            for name in entries:
                p = PurePosixPath(name)
                if (p.is_absolute() or "\\" in name or ".." in p.parts or EXCLUDE.intersection(p.parts)
                        or p.suffix.lower() in {".pyc", ".pyo", ".tmp", ".olean", ".ilean"}):
                    raise ValueError(f"Unexpected distribution member: {name}")
            all_entries[kind] = {name: bundle.read(name) for name in entries}
    source, evidence, numerical = (all_entries[kind] for kind in CATEGORIES)
    if any(normalized(data) != data for data in source.values()):
        raise ValueError("SOURCE requires LF-normalized files")
    if parse(evidence["SOURCE_SHA256_LF.json"]) != source_hashes(source):
        raise ValueError("Frozen source inventory differs from SOURCE")
    historical_numeric = numerical[RC5_HOPF_NUMERICAL]
    if index["rc5_hopf_numerical_sha256"] != RC5_HOPF_NUMERICAL_SHA or sha(historical_numeric) != RC5_HOPF_NUMERICAL_SHA:
        raise ValueError("RC5 numerical evidence differs")
    computed = acceptance(source, evidence)
    embedded = evidence[ACCEPTANCE]
    if (computed["RELEASE_QUALIFIED"] is not False or computed != parse(embedded)
            or (out / ACCEPTANCE).read_bytes() != embedded or index["acceptance_sha256"] != sha(embedded)):
        raise ValueError("RC6 release decision differs from evidence and policy")


def export(out, runs):
    current = read(runs / REPORTS["windows"])
    if current["local_sha256_lf"] != local_hashes():
        raise ValueError("Run RC6 certification against the exact source to export")
    source = source_entries(current)
    bridge = ROOT / "EulerBridge"
    bridge_files = (*sorted(bridge.glob("*.lean")), *sorted((bridge / "SSTEulerBridge").glob("*.lean")),
                    bridge / "Verification/AxiomAudit.lean",
                    *(bridge / name for name in ("README.md", ".gitignore", "lean-toolchain", "lakefile.toml", "lake-manifest.json")))
    extra = (CLASSIFICATION, LEDGER, "Integration/T012_HopfIntegralReview_v0.3.1-rc5.md",
             *(AUDIT + name for name in AUDIT_FILES), *(p.relative_to(ROOT).as_posix() for p in bridge_files))
    source.update({name: (ROOT / name).read_bytes() for name in extra})
    source = {name: normalized(data) for name, data in source.items()}
    history = ROOT / ".archive"
    rc4 = history / "SST-Lean_v0.3.1-RC4-t012-hopf/SST-Lean_v0.3.1-RC4_CERTIFICATION_EVIDENCE.zip"
    rc5 = history / "SST-Lean_v0.3.1-RC5-t012-hopf-integral"
    with ZipFile(rc4) as bundle:
        evidence = {name: bundle.read(name) for name in ("rc4-workbench-before.json", "RC4_ACCEPTANCE.json")}
    with ZipFile(rc5 / "SST-Lean_v0.3.1-RC5_CERTIFICATION_EVIDENCE.zip") as bundle:
        evidence[HISTORICAL] = bundle.read(HISTORICAL)
    snapshot = workbench_snapshot()
    evidence["rc4-workbench-after.json"] = json_bytes(snapshot)
    evidence["WORKBENCH_SCIENTIFIC_SOURCES.json"] = json_bytes(scientific_sources(snapshot))
    evidence["SOURCE_SHA256_LF.json"] = json_bytes(source_hashes(source))
    for name in (*REPORTS.values(), BASELINE, "rc5-linux-baseline.log", "rc5-fresh-baseline.json",
                 "rc5-fresh-baseline.log", "rc6-windows.log", "rc6-linux.log",
                 "linux-environment.log", "linux-cache-bootstrap.log", "eulerbridge-build.log",
                 "eulerbridge-kernel.log", "eulerbridge-axioms.log", "historical-verification.json",
                 "LINUX_CERTIFICATION.md"):
        evidence[name] = (runs / name).read_bytes()
    with ZipFile(rc5 / "SST-Lean_v0.3.1-RC5_NUMERICAL_EVIDENCE.zip") as bundle:
        numerical = {RC5_HOPF_NUMERICAL: bundle.read(RC5_HOPF_NUMERICAL)}
    decision = acceptance(source, evidence)
    if decision["RELEASE_QUALIFIED"]:
        raise ValueError("RC6 requires independent review and open formal obligations")
    evidence[ACCEPTANCE] = json_bytes(decision)
    out.mkdir(parents=True, exist_ok=False)
    records = {kind: archive(out, kind, entries, version=VERSION)
               for kind, entries in zip(CATEGORIES, (source, evidence, numerical), strict=True)}
    (out / ACCEPTANCE).write_bytes(evidence[ACCEPTANCE])
    (out / "EXPORT_INDEX.json").write_bytes(json_bytes({
        "release": VERSION, "schema_version": 1, "RELEASE_QUALIFIED": False, "archives": records,
        "acceptance_sha256": sha(evidence[ACCEPTANCE]), "rc5_hopf_numerical_sha256": sha(numerical[RC5_HOPF_NUMERICAL]),
    }))
    verify_export(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--evidence-dir", type=Path)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    if not args.verify_only and args.evidence_dir is None:
        parser.error("--evidence-dir is required when writing the archives")
    try:
        if args.verify_only:
            verify_export(args.out_dir)
        else:
            export(args.out_dir, args.evidence_dir)
    except (OSError, KeyError, ValueError, StopIteration, BadZipFile) as error:
        parser.exit(1, f"RC6 export failed: {error}\n")
    print(f"PASS: RC6 archives verified at {args.out_dir}")


if __name__ == "__main__":
    main()
