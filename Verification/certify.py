"""Run the SST-Lean certification gates from any working directory."""

import argparse
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tomllib
from urllib.parse import quote
from urllib.request import urlopen

from DependencyAudit.audit import audit
from certification_report import ALLOWED_DECLARATION_KINDS, TRUSTED_AXIOMS, new_report, write_report


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_REPORT = ROOT / ".lake/certification/report.json"
CACHE_MODULES = (
    "Mathlib.Data.Int.Basic",
    "Mathlib.Analysis.Real.Sqrt",
    "Mathlib.Analysis.Asymptotics.Defs",
    "Mathlib.Analysis.PSeries",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    "Mathlib.Analysis.InnerProductSpace.Basic",
    "Mathlib.Analysis.InnerProductSpace.Calculus",
    "Mathlib.Analysis.InnerProductSpace.PiL2",
    "Mathlib.Analysis.Normed.Lp.MeasurableSpace",
    "Mathlib.Analysis.Calculus.FDeriv.Symmetric",
    "Mathlib.Analysis.Calculus.ParametricIntervalIntegral",
    "Mathlib.Analysis.Calculus.ParametricIntegral",
    "Mathlib.Analysis.Convex.Deriv",
    "Mathlib.Analysis.SpecialFunctions.Integrals.Basic",
    "Mathlib.Analysis.SpecialFunctions.Log.Deriv",
    "Mathlib.Analysis.SpecialFunctions.Pow.Deriv",
    "Mathlib.Analysis.Real.Pi.Bounds",
    "Mathlib.LinearAlgebra.Trace",
    "Mathlib.LinearAlgebra.CrossProduct",
    "Mathlib.MeasureTheory.Integral.CircleIntegral",
    "Mathlib.MeasureTheory.Integral.DivergenceTheorem",
    "Mathlib.MeasureTheory.Integral.DominatedConvergence",
    "Mathlib.MeasureTheory.Function.L2Space",
    "Mathlib.MeasureTheory.Measure.WithDensity",
    "Mathlib.Topology.MetricSpace.HausdorffDistance",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.FieldSimp",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key {key!r}")
        result[key] = value
    return result


def read_json(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def string_list(record, key):
    values = record.get(key, [])
    require(isinstance(values, list) and all(isinstance(v, str) and v.strip() for v in values),
            f"Expected a list of nonempty strings for {key} in {record.get('id', 'source pin')}")
    require(len(values) == len(set(values)), f"Duplicate {key} entries in {record.get('id', 'source pin')}")
    return values


def check_t012_obligations(entry):
    expected = {
        "T012-A": ("CONDITIONAL_CONCLUSION", "NOT_REQUIRED"),
        "T012-B": ("CONCRETE_WITNESS", "CONSTRUCTED"),
        "T012-C": ("CONCRETE_GEOMETRY", "CONSTRUCTED"),
        "T012-D": ("UNCONDITIONAL_CONCLUSION", "CONSTRUCTED"),
        "T012-E": ("UNRESOLVED", "OPEN"),
    }
    groups = entry.get("sub_obligations", [])
    require(len(groups) == len(expected) and {group["id"] for group in groups} == expected.keys(),
            "Expected exactly T012-A through T012-E")
    assigned = []
    for group in groups:
        ident = group["id"]
        require((group["mathematical_status"], group["witness_status"]) == expected[ident]
                and group["scope"].strip(), f"Invalid mathematical scope for {ident}")
        require((group["physical_applicability"], group["provenance_independence"], group["empirical_status"])
                == ("NOT_APPLICABLE", "NOT_APPLICABLE", "NOT_RUN"), f"Invalid scientific claims for {ident}")
        names = string_list(group, "declarations")
        require(bool(names) == (ident != "T012-E"), f"Invalid declaration inventory for {ident}")
        assigned.extend(names)
        if ident == "T012-D":
            exact_integrals = {"SST.ThinTube.Hopf." + name for name in (
                "hopfShift_linking_eq_neg_one", "hopf_linking_eq_neg_one", "hopfReversed_linking_eq_one")}
            require(set(string_list(group, "conclusions")) == exact_integrals <= set(names),
                    "T012-D must retain the unconditional exact Hopf endpoints")
    require(len(assigned) == len(set(assigned)) and set(assigned) == set(entry["declarations"]),
            "T012 sub-obligations must partition the declaration inventory")


def check_registry(registry, mapping):
    schema = registry["schema_version"]
    require(type(schema) is int and schema in {2, 3}, "Unsupported theorem registry schema")
    require(type(mapping["schema_version"]) is int and mapping["schema_version"] == 1,
            "Unsupported Canon mapping schema")
    sources = mapping["sources"]
    require(isinstance(sources, dict) and sources, "Expected nonempty Canon source locators")
    entries = registry["theorems"]
    require(isinstance(entries, list) and entries, "Expected a nonempty theorem registry")
    legacy = read_json("Integration/LegacyTrefoilSources.json")
    by_id, declarations = {}, set()
    for entry in entries:
        theorem_id = entry["id"]
        require(re.fullmatch(r"SST_T[0-9]{3,}", theorem_id) and theorem_id not in by_id,
                f"Invalid or duplicate theorem ID {theorem_id!r}")
        by_id[theorem_id] = entry
        require(isinstance(entry["scope"], str) and entry["scope"].strip(), f"Missing scope for {theorem_id}")
        names = string_list(entry, "declarations")
        refs = string_list(entry, "canon")
        assumptions = string_list(entry, "assumptions")
        string_list(entry, "unresolved_obligations")
        require("status" not in entry, f"Legacy combined status in {theorem_id}")
        status = entry["formal_proof_status"]
        declared = "PROOF_DECLARED" if schema == 3 else "VERIFIED"
        require(status in {declared, "UNRESOLVED"}, f"Invalid formal proof status for {theorem_id}")
        applicability = entry["physical_applicability"]
        require(applicability in {"NOT_APPLICABLE", "CONDITIONAL", "NOT_ASSESSED"},
                f"Invalid physical applicability for {theorem_id}")
        provenance = entry["provenance_independence"]
        require(provenance in {"NOT_APPLICABLE", "NOT_ASSESSED", "MIXED", "TARGET_DEPENDENT",
                               "UNRESOLVED", "NO_DECLARED_TARGET_PATH",
                               "INDEPENDENT_PROVENANCE_VERIFIED"},
                f"Invalid provenance independence for {theorem_id}")
        # INDEPENDENT_PROVENANCE_VERIFIED is reserved; T033 remains UNRESOLVED until Γ/v/E exist.
        if provenance in {"MIXED", "TARGET_DEPENDENT"}:
            scope = entry.get("provenance_scope")
            require(isinstance(scope, str) and scope.strip(), f"Missing provenance scope for {theorem_id}")
        require(entry["empirical_status"] == "NOT_RUN",
                f"Unsupported empirical status without independent evidence for {theorem_id}")
        if status == "UNRESOLVED":
            require(not names, f"Unresolved {theorem_id} cannot register certified declarations")
        else:
            require(names and refs, f"{theorem_id} needs Lean declarations and Canon locators")
        require(applicability != "CONDITIONAL" or assumptions, f"Conditional {theorem_id} needs explicit assumptions")
        require(set(refs) <= sources.keys(), f"Unknown Canon locator for {theorem_id}: {set(refs) - sources.keys()}")
        require(set(string_list(entry, "research_sources")) <= legacy["sources"].keys(),
                f"Unknown historical source for {theorem_id}")
        for name in names:
            require(name.startswith("SST.") and name not in declarations,
                    f"Invalid or duplicate Lean theorem {name!r} in {theorem_id}")
            declarations.add(name)
        kinds = entry.get("declaration_kinds", {})
        require(isinstance(kinds, dict) and kinds.keys() == set(names) and
                all(kind in ALLOWED_DECLARATION_KINDS for kind in kinds.values()),
                f"Expected an explicit supported kind for each declaration in {theorem_id}")
        if schema >= 3 and theorem_id == "SST_T012":
            check_t012_obligations(entry)
        if "inventory" in entry:
            path = PurePosixPath(entry["inventory"])
            require(path.parts and path.parts[0] == "SST" and ".." not in path.parts
                    and path.suffix == ".lean" and (ROOT / path).is_file(),
                    f"Invalid Lean inventory path for {theorem_id}")

    require(declarations, "No Lean declarations registered for certification")
    for theorem_id, entry in by_id.items():
        related = set(string_list(entry, "related_theorems"))
        require(related <= by_id.keys() - {theorem_id}, f"Invalid related theorem ID for {theorem_id}")
        for field in ("dimension_check", "provenance_check"):
            if field in entry:
                require(entry[field] in declarations, f"Unregistered {field} for {theorem_id}")
    print(f"PASS G0 registry: {len(by_id)} theorem IDs, {len(declarations)} Lean declarations", flush=True)


def normalized(data):
    return data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")


def source_lines(repository, pin, offline):
    repo = re.fullmatch(r"https://github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)", repository)
    commit, path, digest = (pin[key] for key in ("source_commit", "source_path", "sha256_lf"))
    parts = PurePosixPath(path)
    require(repo and re.fullmatch(r"[0-9a-f]{40}", commit) and re.fullmatch(r"[0-9a-f]{64}", digest)
            and path and not parts.is_absolute() and ".." not in parts.parts and "\\" not in path,
            f"Invalid source pin {repository} {path}")
    if offline:
        return None
    url = f"https://raw.githubusercontent.com/{repo[1]}/{commit}/{quote(path)}"
    with urlopen(url, timeout=30) as response:
        content = normalized(response.read())
    require(hashlib.sha256(content).hexdigest() == digest, f"SHA-256 mismatch for {path} at {commit}")
    return content.decode("utf-8").split("\n")


def check_locator(lines, locator, label):
    line = locator["line"]
    anchor = locator.get("anchor", "")
    require(type(line) is int and line > 0 and isinstance(anchor, str), f"Invalid locator for {label}")
    if lines is not None:
        require(line <= len(lines) and lines[line - 1].strip(), f"Missing source line {line} for {label}")
        if anchor:
            require(f"\\label{{{anchor}}}" in lines[line - 1], f"Missing {anchor} at line {line} for {label}")


def check_sources(mapping, inventory, offline):
    require(inventory["canonVersion"] == mapping["version"], "Lean inventory and Canon versions differ")
    workbench = read_json("Integration/WorkbenchMapping.json")
    closure = workbench["electron_closure"]
    main = source_lines(mapping["repository"], mapping, offline)
    research = source_lines(mapping["repository"], mapping["research_track"], offline)
    notes = source_lines(workbench["repository"], closure, offline)
    for name, locator in mapping["sources"].items():
        check_locator(main, locator, name)
    documents = {"mainCanon": main, "researchTrack": research}
    for constant in inventory["constants"]:
        locator = constant["source"]
        check_locator(documents[locator["document"]], locator, constant["id"])
    for locator in string_list(closure, "locators"):
        if notes is not None:
            pattern = re.compile(r"\*\*" + re.escape(locator) + r"\b")
            require(any(pattern.search(line) for line in notes), f"Missing Workbench locator {locator}")
    if offline:
        print("NOT_RUN G0 source content: offline requested; verified pin and locator metadata", flush=True)
    else:
        print(f"PASS G0 source content: 3 pinned files, {len(mapping['sources'])} Canon locators, "
              f"{len(inventory['constants'])} constant locators and {len(closure['locators'])} Workbench locators",
              flush=True)


def source_pins(mapping, workbench):
    pins = []
    for name, repository, pin in (
        ("main_canon", mapping["repository"], mapping),
        ("research_track", mapping["repository"], mapping["research_track"]),
        ("workbench_provenance", workbench["repository"], workbench["electron_closure"]),
    ):
        pins.append({"id": name, "repository": repository, **{
            key: pin[key] for key in ("source_commit", "source_path", "sha256_lf")
        }})
    return pins


def local_hashes():
    paths = [
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "SST.lean", "AXIOMS.md",
        "THEOREM_REGISTRY.json", "CANON_MAPPING.json", ".github/workflows/certification.yml",
        "scripts/bootstrap.cmd", "scripts/certify.cmd", "scripts/certify.sh",
        "Integration/FormalIntegrityRemediationLedger.md", "Integration/RouteBProofObligations.md",
    ]
    paths.extend(name for name in ("RELEASE_METADATA.json", "requirements-release.txt")
                 if (ROOT / name).is_file())
    for base, patterns in (("SST", ("*.lean",)), ("Verification", ("*.lean", "*.py", "*.md", "*.json")),
                           ("Integration", ("*.json",))):
        paths.extend(p.relative_to(ROOT).as_posix() for pattern in patterns for p in (ROOT / base).rglob(pattern))
    return {path: hashlib.sha256(normalized((ROOT / path).read_bytes())).hexdigest() for path in sorted(paths)}


def validate_parity_cases(suite, registry, workbench):
    require(suite["schema_version"] == 1 and re.fullmatch(r"\d+\.\d+\.\d+", suite["suite_version"]),
            "Invalid Workbench parity suite version")
    require(suite["source"] == "electron_closure", "Unknown Workbench parity pin")
    known_ids = {entry["id"] for entry in registry["theorems"]}
    locators = set(workbench["electron_closure"]["locators"])
    ids = set()
    require(suite["cases"], "Missing Workbench parity cases")
    for case in suite["cases"]:
        case_id = case["id"]
        require(re.fullmatch(r"G8-WB-\d{3}", case_id) and case_id not in ids, "Invalid Workbench case ID")
        ids.add(case_id)
        require(case["status"] == "NOT_RUN", f"{case_id} cannot claim a comparison without execution")
        theorems = set(string_list(case, "theorems"))
        require(theorems and theorems <= known_ids and case["source_locator"] in locators,
                f"Missing theorem or source mapping for {case_id}")
        require(case["inputs"] and case["calculation"].strip() and case["scope"].strip(),
                f"Missing comparison definition for {case_id}")
        for quantity in (*case["inputs"].values(), case["expected"]):
            number = quantity["value"]
            require(type(number) in (int, float) and math.isfinite(number) and quantity["unit"].strip(),
                    f"Invalid quantity in {case_id}")
        atol, rtol = case["absolute_tolerance"], case["relative_tolerance"]
        require(all(type(v) in (int, float) and math.isfinite(v) and v >= 0 for v in (atol, rtol))
                and (atol > 0 or rtol > 0), f"Invalid tolerance for {case_id}")


def lake_executable():
    found = shutil.which("lake")
    if found:
        return found
    # lean-action may register a bash-style PATH entry that cmd/Python miss on Windows.
    for candidate in (
        Path.home() / ".elan" / "bin" / "lake.exe",
        Path.home() / ".elan" / "bin" / "lake",
    ):
        if candidate.is_file():
            return str(candidate)
    raise FileNotFoundError(
        "lake not found via shutil.which('lake') or ~/.elan/bin; "
        f"PATH={os.environ.get('PATH', '')!r}"
    )


def lake(*args, capture=False):
    return subprocess.run([lake_executable(), *args], cwd=ROOT, check=True, encoding="utf-8",
                          stdout=subprocess.PIPE if capture else None).stdout


def check_toolchain(config):
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    lean = lake("env", "lean", "--version", capture=True).strip()
    expected = re.fullmatch(r"leanprover/lean4:v([\w.-]+)", toolchain)
    observed = re.match(r"Lean \(version ([^, )]+)", lean)
    require(expected and observed and expected[1] == observed[1], "Installed Lean differs from lean-toolchain")
    manifest = read_json("lake-manifest.json")
    locked = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    configured = next(p["rev"] for p in config["require"] if p["name"] == "mathlib")
    mathlib_dir = ROOT / manifest["packagesDir"] / "mathlib"
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=mathlib_dir, check=True,
                          capture_output=True, encoding="utf-8").stdout.strip()
    require(re.fullmatch(r"[0-9a-f]{40}", locked) and locked == configured == head,
            "Mathlib configuration, lock or installed checkout differ")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=mathlib_dir, check=True)
    return {"toolchain_pin": toolchain, "lean_version": observed[1], "lean_version_output": lean,
            "mathlib_commit": head}


def check_kernel(evidence_dir=None):
    expected = {"SST", *(".".join(p.relative_to(ROOT).with_suffix("").parts)
                         for p in (ROOT / "SST").rglob("*.lean"))}
    print("G2 kernel replay: lake env leanchecker SST --verbose", flush=True)
    output = lake("env", "leanchecker", "SST", "--verbose", capture=True)
    if evidence_dir is not None:
        (evidence_dir / "kernel-replay.log").write_text(output, encoding="utf-8", newline="\n")
    modules = re.findall(r"^replaying (\S+)\s*$", output, re.MULTILINE)
    require(set(modules) == expected and len(modules) == len(expected), "Incomplete SST kernel replay")
    return sorted(modules)


def constructive_euler_axioms(output):
    namespace = "SST.Verification.ConstructiveEulerWitness."
    expected = {
        "abcBeltramiVelocity_contDiff", "abcBeltramiVelocity_ne_zero",
        "abcBeltramiVelocity_div", "abcBeltramiVelocity_curl", "abcBeltramiVelocity_euler",
        "swirlColumnVelocity_contDiff", "swirlColumnVelocity_eq_zero_of_one_le",
        "swirlColumnVelocity_ne_zero", "swirlColumnVelocity_div", "swirlColumnPressure_hasFDerivAt",
        "swirlColumnVelocity_euler", "axisymmetric_gradShafranov_lamb_is_gradient",
        "numericalResidualSmall_not_existence_proof",
    }
    records = {}
    pattern = r"^'" + re.escape(namespace) + r"(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for name, raw in re.findall(pattern, output, re.MULTILINE):
        axioms = [axiom.strip() for axiom in raw.split(",") if axiom.strip()]
        require(name not in records and set(axioms) <= TRUSTED_AXIOMS,
                f"Duplicate endpoint or unapproved axiom in constructive Euler witness {name}")
        records[name] = axioms
    require(records.keys() == expected, "Incomplete or unexpected constructive Euler axiom audit")
    return records


def check_constructive_euler_witness(evidence_dir=None):
    build_dir = ROOT / ".lake/build/lib/lean/Verification"
    build_dir.mkdir(parents=True, exist_ok=True)
    modules = ("RubanPressureResidual", "ConstructiveEulerWitness")
    for module in modules:
        output = lake("env", "lean", "-DwarningAsError=true", "-o",
                      str(build_dir / f"{module}.olean"), f"Verification/{module}.lean", capture=True)
    axioms = constructive_euler_axioms(output)
    qualified = [f"Verification.{module}" for module in modules]
    replay = lake("env", "leanchecker", *qualified, "--verbose", capture=True)
    replayed = re.findall(r"^replaying (\S+)\s*$", replay, re.MULTILINE)
    require(sorted(replayed) == sorted(qualified), "Incomplete constructive Euler kernel replay")
    if evidence_dir is not None:
        (evidence_dir / "constructive-euler-witness-axioms.json").write_text(
            json.dumps(axioms, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        (evidence_dir / "constructive-euler-witness-replay.log").write_text(
            replay, encoding="utf-8", newline="\n")
    print(f"PASS G6 constructive Euler: {len(axioms)} axiom-checked endpoints, "
          f"{len(replayed)} separately replayed verification modules", flush=True)


def check_environment_coverage(payload, registered, exclusions, report):
    """Compare Lean's public theorem inventory with registration and exact exclusions."""
    inventory = {entry["name"]: entry["module"] for entry in payload["public_theorems"]}
    require(len(inventory) == len(payload["public_theorems"]), "Duplicate public Lean theorem")
    require(exclusions["schema_version"] == 1, "Invalid theorem exclusion manifest")
    approved = exclusions["exclusions"]
    for name, entry in approved.items():
        require(isinstance(entry["reason"], str) and entry["reason"].strip() and
                entry["kind"] in {"generated", "support"}, f"Invalid theorem exclusion for {name}")
    extra = inventory.keys() - registered
    missing = [{"name": name, "module": inventory[name]} for name in sorted(extra - approved.keys())]
    stale = sorted(approved.keys() - extra)
    wrong_module = sorted(name for name in extra & approved.keys()
                          if approved[name]["module"] != inventory[name])
    report["environment_coverage"] = {
        "public_theorem_count": len(inventory),
        "registered_public_count": len(inventory.keys() & registered),
        "explicit_exclusion_count": len(extra & approved.keys()),
        "excluded_public_theorems": [
            {"name": name, **approved[name]} for name in sorted(extra & approved.keys())
        ],
        "unregistered_public_theorems": missing,
        "stale_exclusions": stale,
        "wrong_module_exclusions": wrong_module,
        "unsafe_declarations": payload["unsafe_declarations"],
    }
    require(not missing and not stale and not wrong_module,
            "Reverse theorem coverage failed; inspect environment_coverage in the report")
    require(not payload["unsafe_declarations"], "Unsafe declarations in the imported SST environment")


def check_axioms(registry, modules, report, evidence_dir=None):
    output = lake("env", "lean", "-DwarningAsError=true", "Verification/AxiomAudit.lean", capture=True)
    if evidence_dir is not None:
        (evidence_dir / "axiom-audit.json").write_text(output, encoding="utf-8", newline="\n")
    payload = json.loads(output)
    require(sorted(payload["modules"]) == modules, "Axiom audit and kernel replay module sets differ")
    expected = {(entry["id"], name) for entry in registry["theorems"] for name in entry.get("declarations", [])}
    evidence = {}
    for record in payload["declarations"]:
        key = (record["theorem_id"], record["name"])
        axioms = string_list(record, "axioms")
        require(key in expected and key not in evidence and set(axioms) <= TRUSTED_AXIOMS,
                f"Invalid axiom evidence for {key}")
        evidence[key] = sorted(axioms)
    require(evidence.keys() == expected, "Missing registered theorem axiom evidence")
    check_environment_coverage(payload, {name for _, name in expected},
                               read_json("Verification/PublicTheoremExclusions.json"), report)
    return evidence


def dependency_results(graph, contract, mapping, inventory, *, check_electron_mass_flags=False,
                       expected_canonical="TARGET_DEPENDENT", expected_independent="UNRESOLVED",
                       label="G5"):
    for name, node in graph["nodes"].items():
        if "canon" in node:
            require(node["canon"] in mapping["sources"], f"Unknown Canon locator for dependency graph node {name}")
    routes = audit(graph, contract)
    columns = {record["id"]: record for record in inventory["constants"]}
    canonical = routes[contract["canonical_route"]]
    independent = routes[contract["candidate_route"]]
    if check_electron_mass_flags:
        for name, constant in contract["lean_constants"].items():
            has_target = any(name in path for path in canonical["target_paths"])
            require(has_target == columns[constant]["electronMassAfterReduction"],
                    f"Lean provenance and graph target paths differ at {name}")
    require(canonical["status"] == expected_canonical and independent["status"] == expected_independent,
            f"{label} route results differ from the expected provenance baseline")
    return {"canonical": canonical, "independent": independent}


def t045_dependency_results(mapping, inventory):
    graph = read_json("Integration/IndependentFineStructureDependencies.json")
    contract = read_json("Integration/IndependentFineStructureRouteContract.json")
    result = dependency_results(graph, contract, mapping, inventory, label="G5-T045")
    names = {
        "geometric": "geometric_leading_term_route",
        "b004_spectral": "b004_relative_rt_spectral_route",
        "b001_finite_cell": "b001_finite_cell_route",
        "optional_twist": "optional_physical_twist_route",
    }
    checked = audit({**graph, "routes": list(names.values())})
    result["branches"] = {name: checked[route] for name, route in names.items()}
    return result


def run_check(report, name, action):
    report["checks"][name] = "FAIL"
    result = action()
    report["checks"][name] = "PASS"
    return result


def certify(args, report):
    evidence_dir = getattr(args, "evidence_dir", None)

    def metadata():
        registry = read_json("THEOREM_REGISTRY.json")
        mapping = read_json("CANON_MAPPING.json")
        workbench = read_json("Integration/WorkbenchMapping.json")
        parity = read_json("Integration/WorkbenchParityCases.json")
        config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        check_registry(registry, mapping)
        validate_parity_cases(parity, registry, workbench)
        report["project_version"] = config["version"]
        if (ROOT / "RELEASE_METADATA.json").is_file():
            identity = read_json("RELEASE_METADATA.json")
            require(identity["package_version"] == config["version"], "Release metadata and Lake version differ")
            report["release_identity"] = identity["release"]
        report["external_source_pins"] = source_pins(mapping, workbench)
        report["historical_source_manifest"] = "Integration/LegacyTrefoilSources.json"
        report["local_sha256_lf"] = local_hashes()
        report["theorems"] = [
            {**entry, "assumptions": entry.get("assumptions", []),
             "formal_proof_status": ("PROOF_DECLARED" if entry["formal_proof_status"] == "VERIFIED"
                                     else entry["formal_proof_status"]),
             "declarations": [{"name": name, "axioms": None, "kind": entry["declaration_kinds"][name]}
                              for name in entry.get("declarations", [])]}
            for entry in registry["theorems"]
        ]
        report["workbench_parity_plan"] = {
            "suite_version": parity["suite_version"],
            "case_status": {case["id"]: case["status"] for case in parity["cases"]},
        }
        return registry, mapping, config

    registry, mapping, config = run_check(report, "registry", metadata)
    if args.bootstrap:
        # Fetch the full Mathlib lake cache (not only CACHE_MODULES) so Windows CI
        # does not rebuild large transitive Mathlib slices under the job timeout.
        run_check(report, "cache_bootstrap", lambda: lake("exe", "cache", "get"))
    run_check(report, "build", lambda: lake("build"))
    report["toolchain"] = run_check(report, "toolchain_pins", lambda: check_toolchain(config))
    report["kernel_modules"] = run_check(report, "kernel_replay", lambda: check_kernel(evidence_dir))
    print(f"PASS G2: pinned Lean build and kernel replay of {len(report['kernel_modules'])} modules", flush=True)
    axioms = run_check(report, "axiom_and_placeholder_audit",
                       lambda: check_axioms(registry, report["kernel_modules"], report, evidence_dir))
    for item in report["theorems"]:
        for declaration in item["declarations"]:
            declaration["axioms"] = axioms[(item["id"], declaration["name"])]
    print(f"PASS G3/G4: audited {len(axioms)} registered declarations", flush=True)
    inventory = run_check(report, "constant_inventory", lambda: json.loads(lake(
        "env", "lean", "-DwarningAsError=true", "--run", "Verification/ConstantAudit.lean", capture=True)))
    report["constant_inventory_count"] = len(inventory["constants"])
    print(f"PASS G1: Lean exported {len(inventory['constants'])} checked inventory entries", flush=True)
    if args.offline:
        run_check(report, "registry", lambda: check_sources(mapping, inventory, True))
    else:
        run_check(report, "source_content", lambda: check_sources(mapping, inventory, False))

    report["dependency_audit"] = run_check(report, "dependency_audit", lambda: dependency_results(
        read_json("Integration/ElectronMassDependencies.json"),
        read_json("Integration/ElectronMassRouteContract.json"), mapping, inventory,
        check_electron_mass_flags=True, label="G5-mass"))
    report["fine_structure_dependency_audit"] = run_check(
        report, "fine_structure_dependency_audit",
        lambda: dependency_results(
            read_json("Integration/FineStructureDependencies.json"),
            read_json("Integration/FineStructureRouteContract.json"), mapping, inventory,
            check_electron_mass_flags=False, label="G5-alpha"))
    report["route_b_dependency_audit"] = run_check(
        report, "route_b_dependency_audit",
        lambda: dependency_results(
            read_json("Integration/RouteBAlphaDependencies.json"),
            read_json("Integration/RouteBAlphaRouteContract.json"), mapping, inventory,
            check_electron_mass_flags=False, label="G5-routeB"))
    report["twisted_core_dependency_audit"] = run_check(
        report, "twisted_core_dependency_audit",
        lambda: dependency_results(
            read_json("Integration/TwistedCorePressurePhaseDependencies.json"),
            read_json("Integration/TwistedCorePressurePhaseRouteContract.json"), mapping, inventory,
            check_electron_mass_flags=False, label="G5-twist"))
    report["t045_independent_fs_dependency_audit"] = run_check(
        report, "t045_independent_fs_dependency_audit",
        lambda: t045_dependency_results(mapping, inventory))
    package_pin = read_json("Integration/TwistedCorePressurePhase_v0.1.1/PACKAGE_PIN.json")
    require(isinstance(package_pin.get("zip_sha256"), str) and len(package_pin["zip_sha256"]) == 64,
            "TwistedCore package hash pin missing or malformed")
    require(package_pin.get("scientific_status") == "EXPLORATORY_NOT_CERTIFIED",
            "TwistedCore package scientific status must remain exploratory")
    ruban_cert = read_json("Integration/RubanT023GeometryCertificate.json")
    seed = ruban_cert["seed"]
    seed_path = ROOT / seed["path_bundled"]
    seed_digest = hashlib.sha256(seed_path.read_bytes()).hexdigest()
    require(seed_digest == seed["expected_sha256"] == seed["sha256"],
            "Ruban T023 geometry certificate SHA mismatch")
    report["ruban_bundled_fixture_sha256"] = seed_digest
    print("G5 audit_execution=PASS canonical_mass_route=TARGET_DEPENDENT "
          "independent_mass_route=UNRESOLVED physical_closure=UNRESOLVED", flush=True)
    print("G5-alpha audit_execution=PASS canonical_alpha_route=TARGET_DEPENDENT "
          "independent_alpha_route=UNRESOLVED", flush=True)
    print("G5-routeB audit_execution=PASS canonical_route_b_geometry=TARGET_DEPENDENT "
          "independent_route_b_candidate=UNRESOLVED", flush=True)
    print("G5-twist audit_execution=PASS canonical_twist_route=TARGET_DEPENDENT "
          "independent_twist_route=UNRESOLVED", flush=True)
    print("G5-T045 audit_execution=PASS calibrated_geometric_leading=TARGET_DEPENDENT "
          "independent_fine_structure=UNRESOLVED", flush=True)
    def boundary_examples():
        for module in ("BoundarySmoke", "SolerDyadic", "ThreeVortexCollapse", "DraftTubeBenchmark"):
            lake("env", "lean", "-DwarningAsError=true", f"Verification/{module}.lean")
        check_constructive_euler_witness(evidence_dir)

    run_check(report, "boundary_examples", boundary_examples)
    run_check(report, "negative_regressions", lambda: subprocess.run(
        [sys.executable, "-B", "-m", "unittest", "discover", "-s", "Verification", "-p", "test_*.py"],
        cwd=ROOT, check=True))
    print("PASS G6: Lean boundary examples and certification regressions", flush=True)
    print("NOT_RUN G7/G8/G9: independent review, Workbench numerical parity and empirical validation", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bootstrap", action="store_true", help="fetch the pinned Mathlib cache before checking")
    parser.add_argument("--offline", action="store_true", help="skip remote source verification with dependencies available")
    parser.add_argument("--report", type=Path, default=DEFAULT_REPORT, help="path for the JSON certification report")
    parser.add_argument("--evidence-dir", type=Path, help="save raw kernel and Lean environment evidence here")
    args = parser.parse_args()
    if args.bootstrap and args.offline:
        parser.error("--bootstrap fetches Mathlib artifacts and cannot be combined with --offline")
    if args.evidence_dir is not None:
        args.evidence_dir.mkdir(parents=True, exist_ok=True)
    report = new_report(args.offline, args.bootstrap)
    failure = None
    try:
        certify(args, report)
    except (OSError, KeyError, TypeError, ValueError, StopIteration, subprocess.CalledProcessError) as error:
        failure = error
    try:
        write_report(args.report, report)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"Could not export certification report: {error}\n")
    print(f"Certification report: {args.report}", flush=True)
    if failure is not None:
        parser.exit(1, f"Certification failed: {failure}\n")
    print(f"Automated execution: {report['execution_status']}", flush=True)


if __name__ == "__main__":
    main()
