"""Verify the live T036/T054 recovery against the pinned RC7 SOURCE.

Adapted from the RC7 ITG handoff. The dry run emits a JSON receipt to stdout.
"""

import argparse
import json
import subprocess
import tomllib
from pathlib import Path

from certify import normalized
from release_archive import fingerprint, sha, verify_artifact


NATIVE = "SST/FiniteCore/RubanTwistedRibbon.lean"
INTRINSIC = "SST/FiniteCore/RubanIntrinsicTwist.lean"
NATIVE_DECL = "SST.FiniteCore.rubanTwistedRibbon_native_twist_eq_integral"
INTRINSIC_DECL = "SST.FiniteCore.torusNativeTwistIntegral_tendsto_thin"
EXPECTED = {
    NATIVE: "d1b2cccc3c6dfcdf0a54687e688506afb59646a7f77d44393dc7e64c84506859",
    INTRINSIC: "da6109c816c8b9366c49bc5c21a7d10d18fa26736746039a77055f9162f20bb9",
}
ENTRY = "SST.lean"
REGISTRY = "THEOREM_REGISTRY.json"


def expected_entry(parent):
    anchor = b"import SST.FiniteCore.RubanTwistedRibbon\n"
    if parent.count(anchor) != 1:
        raise ValueError("RC7 entry point lacks a unique Ruban twisted ribbon import")
    return parent.replace(anchor, anchor + b"import SST.FiniteCore.RubanIntrinsicTwist\n")


def expected_registry(parent, receipt):
    families = parent["theorems"]
    native = next(family for family in families if family["id"] == "SST_T036")
    if NATIVE_DECL in native["declarations"] or any(f["id"] == "SST_T054" for f in families):
        raise ValueError("RC7 registry already contains an overlay endpoint")
    intrinsic = {
        key: value for key, value in receipt.items()
        if key not in {"formal_verification_execution", "kernel_checked"}
    }
    intrinsic["declarations"] = [declaration["name"] for declaration in receipt["declarations"]]
    if intrinsic["id"] != "SST_T054" or intrinsic["declarations"] != [INTRINSIC_DECL]:
        raise ValueError("Unexpected T054 historical receipt")
    native["declarations"].append(NATIVE_DECL)
    native["declaration_kinds"][NATIVE_DECL] = "substantive_proof"
    families.append(intrinsic)
    return parent


def configuration_delta(parent, live):
    parent_config = tomllib.loads(parent.decode())
    live_config = tomllib.loads(live.decode())
    versions = {"RC7": parent_config.pop("version"), "live": live_config.pop("version")}
    if parent_config != live_config:
        raise ValueError("Lake configuration differs beyond the package version")
    return versions


def run(repo, source):
    integration = repo / "Integration"
    identity = json.loads((integration / "RC7_BASELINE_IDENTITY.json").read_bytes())
    archive = source.read_bytes()
    if sha(archive) != identity["source_archive_sha256"]:
        raise ValueError("RC7 SOURCE archive digest differs from the handoff")
    parent, _, _ = verify_artifact(archive, "SOURCE", identity["release"])
    if fingerprint(parent) != identity["source_fingerprint"]:
        raise ValueError("RC7 SOURCE fingerprint differs from the handoff")

    top = subprocess.run(["git", "-C", str(repo), "rev-parse", "--show-toplevel"],
                         capture_output=True, text=True, check=True)
    if Path(top.stdout.strip()).resolve() != repo:
        raise ValueError("The live directory must be the root of the Git worktree")

    pins = identity["protected_files_lf"] | identity["dependency_files_lf"]
    if any(sha(normalized(parent[name])) != digest for name, digest in pins.items()):
        raise ValueError("Protected handoff inventory differs from the verified RC7 archive")

    versions = configuration_delta(parent["lakefile.toml"], (repo / "lakefile.toml").read_bytes())
    expected = pins | EXPECTED | {ENTRY: sha(expected_entry(normalized(parent[ENTRY])))}
    del expected["lakefile.toml"]
    drift = [
        name for name, digest in sorted(expected.items())
        if not (repo / name).is_file() or sha(normalized((repo / name).read_bytes())) != digest
    ]
    drift.extend(sorted(
        path.relative_to(repo).as_posix() for path in (repo / "SST").rglob("*.lean")
        if path.relative_to(repo).as_posix() not in expected
    ))

    registry = json.loads((repo / REGISTRY).read_bytes())
    receipt = json.loads((integration / "T054_HISTORICAL_RECEIPT.json").read_bytes())
    reference = expected_registry(json.loads(parent[REGISTRY]), receipt)
    for candidate in (registry, reference):
        for family in candidate["theorems"]:
            family["declarations"].sort()
    if registry != reference:
        drift.append(REGISTRY)

    return {
        "status": "BLOCKED" if drift else "READY_FOR_RECERTIFICATION",
        "parent": identity["release"],
        "parent_source_archive_sha256": sha(archive),
        "parent_source_fingerprint": identity["source_fingerprint"],
        "git_root_verified": True,
        "verified_lake_package_versions": versions,
        "recovery": {
            name: {
                "expected_sha256_lf": digest,
                "status": "SOURCE_MISMATCH" if name in drift else "EXACT_SOURCE_FOUND",
            }
            for name, digest in EXPECTED.items()
        },
        "unexpected_drift": drift,
        "live_registry_families": len(registry["theorems"]),
        "live_registry_declarations": sum(len(f["declarations"]) for f in registry["theorems"]),
        "kernel_replay": "NOT_RUN",
        "axiom_audit": "NOT_RUN",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--source", type=Path, required=True, help="frozen RC7 SOURCE archive")
    args = parser.parse_args()
    try:
        report = run(args.repo.resolve(), args.source)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Recovery dry run failed: {error}\n")
    print(json.dumps(report, indent=2))
    return report["status"] == "BLOCKED"


if __name__ == "__main__":
    raise SystemExit(main())
