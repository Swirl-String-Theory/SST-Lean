"""Run the SST-Lean bootstrap certification gates from any working directory."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from urllib.parse import quote
from urllib.request import urlopen

from DependencyAudit.audit import audit


ROOT = Path(__file__).resolve().parents[1]
CACHE_MODULES = (
    "Mathlib.Data.Int.Basic",
    "Mathlib.Analysis.Real.Sqrt",
    "Mathlib.Analysis.Asymptotics.Defs",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    "Mathlib.Analysis.InnerProductSpace.Basic",
    "Mathlib.Analysis.InnerProductSpace.Calculus",
    "Mathlib.Analysis.InnerProductSpace.PiL2",
    "Mathlib.Analysis.Calculus.FDeriv.Symmetric",
    "Mathlib.Analysis.Calculus.ParametricIntervalIntegral",
    "Mathlib.Analysis.Calculus.ParametricIntegral",
    "Mathlib.LinearAlgebra.Trace",
    "Mathlib.MeasureTheory.Integral.CircleIntegral",
    "Mathlib.MeasureTheory.Integral.DivergenceTheorem",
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


def check_registry(registry, mapping):
    for name, document in (("THEOREM_REGISTRY.json", registry), ("CANON_MAPPING.json", mapping)):
        require(type(document["schema_version"]) is int and document["schema_version"] == 1,
                f"Unsupported schema version in {name}")
    sources = mapping["sources"]
    require(isinstance(sources, dict) and sources, "Expected nonempty Canon source locators")
    entries = registry["theorems"]
    require(isinstance(entries, list) and entries, "Expected a nonempty theorem registry")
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
        status = entry["status"]
        require(status in {"PROVEN", "CONDITIONAL", "UNRESOLVED"}, f"Unknown status for {theorem_id}")
        if status == "UNRESOLVED":
            require(not names, f"Unresolved {theorem_id} cannot register certified declarations")
        else:
            require(names and refs, f"{theorem_id} needs Lean declarations and Canon locators")
        require(status != "CONDITIONAL" or assumptions, f"Conditional {theorem_id} needs explicit assumptions")
        require(set(refs) <= sources.keys(), f"Unknown Canon locator for {theorem_id}: {set(refs) - sources.keys()}")
        for name in names:
            require(name.startswith("SST.") and name not in declarations,
                    f"Invalid or duplicate Lean theorem {name!r} in {theorem_id}")
            declarations.add(name)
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
        content = response.read().replace(b"\r\n", b"\n").replace(b"\r", b"\n")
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


def lake(*args, capture=False):
    return subprocess.run(["lake", *args], cwd=ROOT, check=True, encoding="utf-8",
                          stdout=subprocess.PIPE if capture else None).stdout


def certify(args):
    registry = read_json("THEOREM_REGISTRY.json")
    mapping = read_json("CANON_MAPPING.json")
    check_registry(registry, mapping)
    if args.bootstrap:
        lake("exe", "cache", "get", *CACHE_MODULES)
    lake("build")
    print("PASS G2: Lean build", flush=True)
    lake("env", "lean", "-DwarningAsError=true", "Verification/AxiomAudit.lean")
    inventory = json.loads(lake("env", "lean", "-DwarningAsError=true", "--run",
                                "Verification/ConstantAudit.lean", capture=True))
    print(f"PASS G1: Lean exported {len(inventory['constants'])} checked inventory entries", flush=True)
    check_sources(mapping, inventory, args.offline)

    graph = read_json("Integration/ElectronMassDependencies.json")
    for name, node in graph["nodes"].items():
        if "canon" in node:
            require(node["canon"] in mapping["sources"], f"Unknown Canon locator for dependency graph node {name}")
    routes = audit(graph)
    print("PASS G5: declared dependency routes audited")
    print(json.dumps(routes, indent=2))
    lake("env", "lean", "-DwarningAsError=true", "Verification/BoundarySmoke.lean")
    print("PASS G6: boundary and regression examples", flush=True)
    print("NOT_RUN G7/G8/G9: independent review, Workbench numerical parity and physical validation")
    if args.offline:
        print("Offline checks passed. Full automated certification requires source verification.")
    else:
        print("SST-Lean v0.1.0 automated certification passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bootstrap", action="store_true", help="fetch the pinned Mathlib cache before checking")
    parser.add_argument("--offline", action="store_true", help="skip remote source verification with dependencies available")
    args = parser.parse_args()
    if args.bootstrap and args.offline:
        parser.error("--bootstrap fetches Mathlib artifacts and cannot be combined with --offline")
    try:
        certify(args)
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Certification failed: {error}\n")


if __name__ == "__main__":
    main()
