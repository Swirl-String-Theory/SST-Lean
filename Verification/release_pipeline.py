"""Freeze, certify and exercise exact SST-Lean release candidates."""

from datetime import datetime, timezone
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time
import tomllib
from tempfile import TemporaryDirectory

from certification_report import validate_report
from certify import ROOT, local_hashes, normalized
from export_rc3 import json_bytes, parse, sha, test_log_count
from export_rc4 import source_entries
import export_rc6_1_review_archive as legacy
from release_archive import (METADATA, canonical_hash, check_names, extract_files, fingerprint, mathematical_path,
                             source_members, verify_artifact, write_artifact)


VERSION = re.compile(r"(v\d+\.\d+\.\d+)-(RC[1-9]\d*(?:\.[1-9]\d*){0,2})(?:-(r|cert)([1-9]\d*))?\Z")
LOCK_FILES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "requirements-release.txt",
              "EulerBridge/lean-toolchain", "EulerBridge/lakefile.toml", "EulerBridge/lake-manifest.json")
PACKAGING_FILES = (
    "AGENTS.md", ".gitattributes", "Verification/certify.py", "Verification/export_release.py", "Verification/release_archive.py",
    "Verification/release_pipeline.py", "Verification/release_publish.py", "Verification/release_history.py", "Verification/test_release_packaging.py",
    "scripts/export_release.cmd", "scripts/export_release.sh", "requirements-release.txt",
    "Integration/RELEASE_PACKAGING_STANDARD.md", "Integration/ReleaseCandidates/RC6.2.json",
    "Integration/ReleaseCandidates/RC6.2_EXTERNAL_DATA.json",
    "Integration/ReleaseSchemas/RELEASE_METADATA.schema.json", "Integration/ReleaseSchemas/EXPORT_INDEX.schema.json",
    "Integration/ReleaseSchemas/ARTIFACT_MANIFEST.schema.json", "Integration/ReleaseSchemas/SOURCE_MANIFEST.schema.json",
)
# Versioned formal-research policy layer. Included in new freezes; not required of
# historical SOURCE archives that predate the FORMAL_RESEARCH migration.
POLICY_PACKAGING_FILES = (
    "Verification/release_policy.py",
    "Integration/ReleaseSchemas/RELEASE_POLICY.schema.json",
    "Integration/ReleaseSchemas/ACCEPTANCE.schema.json",
    "Integration/ReleasePolicies/v0.3.x.json",
    "Integration/ReleasePolicies/v0.4.0.json",
    "Integration/Decisions/RELEASE_POLICY_MIGRATION_FORMAL_RESEARCH.json",
    "Integration/Decisions/RC8_FORMAL_RESEARCH_RELEASE_AUTHORIZATION.json",
    "Integration/RC8_v0.4.0_DeferredValidationLedger.json",
)
REQUIRED_SOURCE = {
    "SST.lean", "THEOREM_REGISTRY.json", "CANON_MAPPING.json", "AXIOMS.md", "README.md", "ROADMAP.md", "VALIDATION.md",
    ".github/workflows/certification.yml", "Verification/AxiomAudit.lean", "Verification/PublicTheoremExclusions.json",
    "Verification/test_certification.py", "Verification/test_export_rc4.py", "Integration/RouteBProofObligations.md",
    "Integration/LegacyTrefoilSources.json", *LOCK_FILES, *legacy.HISTORICAL_FIXTURES, *PACKAGING_FILES,
}


def version_parts(version):
    m = VERSION.fullmatch(version)
    if not m:
        raise ValueError(f"Unsupported SST-Lean release version: {version}")
    series, candidate, suffix, _ = m.groups()
    return series, version.removeprefix(series + "-"), f"{series}-{candidate}", {
        None: "mathematical", "r": "packaging", "cert": "certification",
    }[suffix]


def check_version_change(kind, old_math, new_math):
    if kind == "mathematical" and old_math == new_math:
        raise ValueError("An unchanged mathematical fingerprint requires a packaging or certification revision")
    if kind != "mathematical" and old_math != new_math:
        raise ValueError("A changed mathematical fingerprint requires a mathematical version")


def check_version_sequence(version, parent):
    _, slug, base, kind = version_parts(version)
    _, old_slug, old_base, _ = version_parts(parent)
    fields = lambda value: tuple(map(int, value.split("-", 1)[0].removeprefix("RC").split(".")))
    if kind == "mathematical" and fields(slug) <= fields(old_slug):
        raise ValueError("A mathematical version must follow its parent")
    if kind != "mathematical" and base != old_base:
        raise ValueError("A revision or independent run must keep its parent's mathematical version")
    if kind != "mathematical" and old_slug.rsplit("-", 1)[-1].startswith("cert" if kind == "certification" else "r"):
        suffix_number = lambda value: int(re.search(r"\d+$", value)[0])
        if suffix_number(slug) <= suffix_number(old_slug):
            raise ValueError("A revision must follow its parent within the same revision class")


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def output_name(version, kind):
    return f"SST-Lean_{version}_{kind}.zip"


def check_source(files):
    required = REQUIRED_SOURCE - {name for name in PACKAGING_FILES if name.startswith("Integration/ReleaseCandidates/")}
    missing = (required | {METADATA}) - files.keys()
    if missing:
        raise ValueError(f"Missing required release source: {sorted(missing)}")
    hidden = {name for name in files if any(part.startswith(".") for part in name.split("/"))}
    allowed_hidden = {".gitignore", ".gitattributes", "EulerBridge/.gitignore", *legacy.HISTORICAL_FIXTURES}
    allowed_hidden.update(name for name in hidden if name.startswith(".github/workflows/")
                          and len(name.split("/")) == 3 and name.endswith((".yml", ".yaml")))
    # Versioned agent/editor guidance under .github (see .cursor/rules/versioned-dotfolders).
    allowed_hidden.update(name for name in hidden if name == ".github/copilot-instructions.md"
                          or (name.startswith(".github/instructions/") and name.endswith(".md")))
    if hidden - allowed_hidden:
        raise ValueError(f"Unapproved hidden SOURCE paths: {sorted(hidden - allowed_hidden)}")
    legacy.check_fixtures(files)
    manifest = parse(files["lake-manifest.json"])
    bridge = parse(files["EulerBridge/lake-manifest.json"])
    root_math = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    target = next(p["rev"] for p in bridge["packages"] if p["name"] == "mathlib")
    if root_math != target or files["lean-toolchain"].strip() != files["EulerBridge/lean-toolchain"].strip():
        raise ValueError("Default build and optional EulerBridge pin different Lean or Mathlib versions")
    for lock in (manifest, bridge):
        for package in lock["packages"]:
            if package["type"] == "git" and not re.fullmatch(r"[0-9a-f]{40}", package["rev"]):
                raise ValueError(f"Unpinned package in Lake lock: {package['name']}")
    identity = parse(files[METADATA])
    if (identity["mathematical_sha256"] != fingerprint(files, mathematical_path)
            or identity["registry_sha256"] != sha(files["THEOREM_REGISTRY.json"])
            or identity["dependency_lock_sha256"] != fingerprint(files, lambda p: p in LOCK_FILES)
            or identity["package_version"] != tomllib.loads(files["lakefile.toml"].decode())["version"]):
        raise ValueError("Release metadata differs from the frozen source")
    if "RELEASE_CLASS" in identity:
        policy_missing = set(POLICY_PACKAGING_FILES) - files.keys()
        if policy_missing:
            raise ValueError(f"Missing formal-research policy source: {sorted(policy_missing)}")
        if (identity["RELEASE_CLASS"] != ("FORMAL_RESEARCH" if identity["release"].startswith("v0.3.") else "SCIENTIFIC_PHYSICAL")
                or identity["FORMAL_MATHEMATICAL_STATUS"] != "PENDING_CERTIFICATION"
                or identity["FORMAL_RELEASE_QUALIFIED"] is not False
                or identity["SCIENTIFIC_STATUS"] != "EXPLORATORY_NOT_CERTIFIED"
                or identity["SCIENTIFIC_RELEASE_QUALIFIED"] is not False
                or identity["PHYSICAL_CLOSURE"] != "UNRESOLVED"
                or identity["RELEASE_QUALIFIED"] is not False):
            raise ValueError("Frozen SOURCE claims a qualification before release evidence exists")
    return identity


def allocate_release(version, parent, scope, series):
    """Allocate a candidate under the exclusive series lock without publishing."""
    series.mkdir(parents=True, exist_ok=True)
    lock = series / ".release-publish.lock"
    lock.mkdir()
    try:
        series_id, slug, _, _ = version_parts(version)
        if not parent.startswith(series_id + "-") or not scope.strip():
            raise ValueError("Allocation requires a parent in the same series and a concrete scope")
        spec_path = ROOT / "Integration/ReleaseCandidates" / f"{slug}.json"
        destination = series / slug
        if spec_path.exists() or destination.exists():
            raise FileExistsError(f"Release version is already allocated: {version}")
        source, archive = history_source(series, parent)
        parent_dir = series / parent.removeprefix(series.name + "-")
        index_path = parent_dir / "EXPORT_INDEX.json"
        acceptance_path = parent_dir / "ACCEPTANCE.json"
        if not index_path.is_file() or not acceptance_path.is_file():
            raise ValueError("Parent must have an existing accepted export index and acceptance record")
        index = parse(index_path.read_bytes())
        acceptance = parse(acceptance_path.read_bytes())
        certification_path = parent_dir / index["archives"]["CERTIFICATION_EVIDENCE"]["file"]
        certification, _, _ = verify_artifact(certification_path, "CERTIFICATION_EVIDENCE", parent)
        current_path = series / "CURRENT_RELEASE.json"
        current = parse(current_path.read_bytes())["release"] if current_path.is_file() else None
        if (index["release"] != parent or index["parent"] != current
                or index["source_sha256"] != fingerprint(source)
                or index["archives"]["SOURCE"]["sha256"] != sha(archive.read_bytes())
                or index["archives"]["CERTIFICATION_EVIDENCE"]["sha256"] != sha(certification_path.read_bytes())
                or any(sha(certification[f"runs/{host}/CERTIFICATE.json"]) != index["certificate_sha256"][host]
                       for host in ("Windows", "Linux"))
                or acceptance.get("WORKING_BASELINE_ACCEPTED") is not True
                or acceptance.get("RELEASE_QUALIFIED") is not False
                or acceptance["PLATFORM_CERTIFICATION"].get("Windows") != "PASS"
                or acceptance["PLATFORM_CERTIFICATION"].get("Linux") != "PASS"):
            raise ValueError("Parent artifacts do not bind the current accepted pointer and certified SOURCE")
        release_class = "FORMAL_RESEARCH" if series_id.startswith("v0.3.") else "SCIENTIFIC_PHYSICAL"
        spec = {
            "schema_version": 1,
            "release": version,
            "scope": scope,
            "parent": parent,
            "parent_source_sha256": index["source_sha256"],
            "parent_source_archive_sha256": sha(archive.read_bytes()),
            "allocation": "ALLOCATED",
            "allocation_lock": ".release-publish.lock",
            "external_publication_authorized": False,
            "RELEASE_CLASS": release_class,
            "FORMAL_MATHEMATICAL_STATUS": "PENDING_CERTIFICATION",
            "FORMAL_RELEASE_QUALIFIED": False,
            "SCIENTIFIC_STATUS": "EXPLORATORY_NOT_CERTIFIED",
            "SCIENTIFIC_RELEASE_QUALIFIED": False,
            "PHYSICAL_CLOSURE": "UNRESOLVED",
            "RELEASE_QUALIFIED": False,
        }
        spec_path.parent.mkdir(parents=True, exist_ok=True)
        with spec_path.open("xb") as stream:
            stream.write(json_bytes(spec))
        return spec_path
    finally:
        lock.rmdir()


def history_source(series, parent):
    path = series / parent.removeprefix(series.name + "-")
    unified = path / output_name(parent, "SOURCE")
    if unified.is_file():
        try:
            return verify_artifact(unified, "SOURCE")[0], unified
        except KeyError:
            from release_history import load_zip
            return load_zip(unified), unified
    from release_history import load_zip
    originals = sorted(path.glob("*.zip"))
    if len(originals) == 1:
        data = load_zip(originals[0])
        prefix = legacy.PREFIX + "/"
        return {k.removeprefix(prefix): v for k, v in data.items() if k.startswith(prefix)}, originals[0]
    raise ValueError(f"Authoritative parent source is unavailable: {parent}")


def parent_overlay(old, archive, spec, spec_path):
    if sha(archive.read_bytes()) != spec["parent_source_sha256"]:
        raise ValueError("Parent SOURCE archive differs from the candidate pin")
    selected = spec["parent_overlay"]
    paths = [*selected["files"], spec_path.relative_to(ROOT).as_posix()]
    check_names(paths)
    if {"THEOREM_REGISTRY.json", METADATA, *LOCK_FILES}.intersection(paths):
        raise ValueError("A parent overlay must retain the pinned locks and select registry families explicitly")
    files = old.copy()
    for name in paths:
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT.resolve()):
            raise ValueError(f"Overlay path escapes the checkout: {name}")
        files[name] = path.read_bytes()
    registry = parse(old["THEOREM_REGISTRY.json"])
    live = {row["id"]: row for row in parse((ROOT / "THEOREM_REGISTRY.json").read_bytes())["theorems"]}
    selected_ids = set(selected["registry_ids"])
    if not selected_ids <= live.keys() & {row["id"] for row in registry["theorems"]}:
        raise ValueError("A parent overlay can replace only existing registry families")
    deferred = selected.get("deferred_declarations", {})
    if not deferred.keys() <= selected_ids:
        raise ValueError("Deferred declarations must belong to selected registry families")
    inherited_names = {name for row in registry["theorems"] for name in row["declarations"]}
    for theorem_id, names in deferred.items():
        row = live[theorem_id]
        omitted = set(names)
        if (len(omitted) != len(names) or not omitted <= set(row["declarations"])
                or omitted & inherited_names):
            raise ValueError(f"Only named additions may be deferred from family {theorem_id}")
        row["declarations"] = [name for name in row["declarations"] if name not in omitted]
        for field in ("declaration_kinds", "proof_classification"):
            if field in row:
                row[field] = {name: kind for name, kind in row[field].items() if name not in omitted}
    registry["theorems"] = [live[row["id"]] if row["id"] in selected_ids else row
                            for row in registry["theorems"]]
    files["THEOREM_REGISTRY.json"] = json_bytes(registry)
    return files, set(old) - {*paths, "THEOREM_REGISTRY.json", METADATA}


def prepare(version, series, out, scope=None, parent=None):
    series_id, _, base, kind = version_parts(version)
    spec_path = ROOT / "Integration/ReleaseCandidates" / f"{version_parts(version)[1]}.json"
    spec = parse(spec_path.read_bytes()) if spec_path.is_file() else {}
    current_path = series / "CURRENT_RELEASE.json"
    current = parse(current_path.read_bytes()) if current_path.is_file() else {}
    if spec and spec["release"] != version:
        raise ValueError("Candidate specification has a different release identity")
    parent = parent or spec.get("parent") or current.get("release")
    scope = scope or spec.get("scope")
    if not parent or not scope or not parent.startswith(series_id + "-") or parent == version:
        raise ValueError("Provide a prior release in the same series and a concrete scope")
    check_version_sequence(version, parent)
    old, parent_archive = history_source(series, parent)
    inherited = set()
    if kind == "certification":
        files, manifest, _ = verify_artifact(parent_archive, "SOURCE")
        origin = manifest["release"]
        if origin != base and version_parts(origin)[2] != base:
            raise ValueError("Certification-only revision must reuse its base release SOURCE bytes")
        check_source(files)
    elif "parent_overlay" in spec:
        if parent != spec["parent"]:
            raise ValueError("A parent overlay must use its recorded parent")
        files, inherited = parent_overlay(old, parent_archive, spec, spec_path)
        origin = parent
    elif "baseline_archive" in spec:
        origin_path = ROOT / spec["baseline_archive"]
        if sha(origin_path.read_bytes()) != spec["baseline_archive_sha256"]:
            raise ValueError("Original candidate baseline archive hash differs")
        legacy.verify(origin_path)
        files, _ = legacy.read_bundle(origin_path)
        files = {k: v for k, v in files.items() if not k.startswith(".lake/")}
        inherited = set(files)
        origin = spec["baseline_release"]
        for name in (*PACKAGING_FILES, *POLICY_PACKAGING_FILES):
            if mathematical_path(name):
                raise ValueError(f"Historical mathematical source overlay prohibited: {name}")
            files[name] = (ROOT / name).read_bytes()
            inherited.discard(name)
        if sum(len(t["declarations"]) for t in parse(files["THEOREM_REGISTRY.json"])["theorems"]) != spec["declarations"]:
            raise ValueError("Historical source does not give the requested theorem inventory")
    else:
        git_files = git_details()
        origin = "working checkout"
        files = source_entries({"local_sha256_lf": local_hashes()})
        for name in (*legacy.REVIEW_DOCUMENTS, *PACKAGING_FILES, *POLICY_PACKAGING_FILES,
                     ".gitattributes", "LICENSE", "NOTICE", "COPYING",
                     "EulerBridge/LICENSE", "EulerBridge/NOTICE", "EulerBridge/.gitignore"):
            if (ROOT / name).is_file():
                files[name] = (ROOT / name).read_bytes()
        # Include first-party launchers and Python inputs even when they are not yet tracked.
        for relative in ("scripts", "Verification", "EulerBridge"):
            for name in git_files["paths"]:
                if (name.startswith(relative + "/") and Path(name).suffix in {".cmd", ".ps1", ".sh", ".py", ".toml"}
                        and not any(part.startswith(".") for part in name.split("/"))):
                    files.setdefault(name, (ROOT / name).read_bytes())
    if kind != "certification":
        package_version = base.removeprefix("v")
        raw, count = re.subn(rb'(?m)^version\s*=\s*"[^"\r\n]+"',
                             f'version = "{package_version}"'.encode(), files["lakefile.toml"], count=1)
        if count != 1:
            raise ValueError("Unable to set the Lake package version")
        files["lakefile.toml"] = raw
        inherited.discard("lakefile.toml")
        git = git_details(include_files=False)
        release_class = "FORMAL_RESEARCH" if version_parts(version)[0].startswith("v0.3.") else "SCIENTIFIC_PHYSICAL"
        files[METADATA] = json_bytes({
            "schema_version": 1, "release": version, "scope": scope, "parent": parent, "kind": kind,
            "package_version": package_version, "origin": origin, "git": git,
            "mathematical_sha256": fingerprint(files, mathematical_path),
            "registry_sha256": sha(files["THEOREM_REGISTRY.json"]),
            "dependency_lock_sha256": fingerprint(files, lambda p: p in LOCK_FILES),
            "release_class": release_class,
            "formal_mathematical_status": "PENDING_CERTIFICATION",
            "formal_release_qualified": False,
            "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
            "scientific_release_qualified": False,
            "physical_closure": "UNRESOLVED",
            "RELEASE_CLASS": release_class,
            "FORMAL_MATHEMATICAL_STATUS": "PENDING_CERTIFICATION",
            "FORMAL_RELEASE_QUALIFIED": False,
            "SCIENTIFIC_STATUS": "EXPLORATORY_NOT_CERTIFIED",
            "SCIENTIFIC_RELEASE_QUALIFIED": False,
            "PHYSICAL_CLOSURE": "UNRESOLVED",
            "RELEASE_QUALIFIED": False,
            "offline_reconstruction": "NOT_RUN",
        })
        check_source(files)
    check_version_change(kind, fingerprint(old, mathematical_path), fingerprint(files, mathematical_path))
    out.mkdir(parents=True, exist_ok=False)
    if kind == "certification":
        source_zip = out / output_name(origin, "SOURCE")
        source_zip.write_bytes(parent_archive.read_bytes())
    else:
        source_zip = out / output_name(version, "SOURCE")
        members = source_members(files, version)
        for name in inherited:
            members[name][1].update(origin=origin, provenance="exact bytes from frozen historical source")
        write_artifact(source_zip, version, "SOURCE", members)
    (out / "CANDIDATE.json").write_bytes(json_bytes({
        "schema_version": 1, "release": version, "scope": scope, "parent": parent, "kind": kind,
        "source_file": source_zip.name, "source_archive_sha256": sha(source_zip.read_bytes()),
        "source_sha256": fingerprint(files), "source_release": parse(files[METADATA])["release"],
    }))
    return source_zip


def git_details(include_files=True):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT, encoding="utf-8")
    result = {"commit": git("rev-parse", "HEAD").strip(), "dirty": bool(git("status", "--porcelain")),
              "role": "packaging checkout; historical proof origin is reported separately"}
    if include_files:
        result["paths"] = set(git("ls-files", "--cached", "--others", "--exclude-standard", "-z").split("\0")) - {""}
        result["paths"] = {p for p in result["paths"] if (ROOT / p).is_file()}
    return result


def read_candidate(path):
    receipt = parse((path / "CANDIDATE.json").read_bytes())
    if receipt["source_file"] != output_name(receipt["source_release"], "SOURCE"):
        raise ValueError("Invalid candidate SOURCE filename")
    source_zip = path / receipt["source_file"]
    if sha(source_zip.read_bytes()) != receipt["source_archive_sha256"]:
        raise ValueError("Frozen candidate archive changed")
    files, _, _ = verify_artifact(source_zip, "SOURCE", receipt["source_release"])
    identity = check_source(files)
    if (identity["release"] != receipt["source_release"] or fingerprint(files) != receipt["source_sha256"]
            or version_parts(receipt["release"])[3] != receipt["kind"]):
        raise ValueError("Candidate receipt differs from the frozen SOURCE")
    if receipt["kind"] != "certification" and any(receipt[key] != identity[key] for key in ("release", "scope", "parent", "kind")):
        raise ValueError("Candidate release identity differs from source metadata")
    return receipt, source_zip, files


def isolated_python(files, destination):
    extract_files(files, destination)
    command = [sys.executable, "-E", "-B", "-m", "unittest", "discover", "-s", "Verification", "-p", "test_*.py"]
    started = time.monotonic()
    run = subprocess.run(command, cwd=destination, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    details = {"status": "PASS" if run.returncode == 0 else "FAIL", "exit_code": run.returncode,
               "seconds": round(time.monotonic() - started, 3), "command": command,
               "os": platform.platform(), "python": platform.python_version(), "working_directory": str(destination),
               "log_sha256": sha(run.stdout)}
    if run.returncode:
        raise ValueError(run.stdout.decode("utf-8", errors="replace"))
    details["tests"] = test_log_count(run.stdout)
    return details, run.stdout


def verify_certification(receipt, files, evidence):
    run = parse(evidence["EXECUTION.json"])
    report = parse(evidence["CERTIFICATE.json"])
    validate_report(report)
    identity = parse(files[METADATA])
    hashes = report["local_sha256_lf"]
    expected_deps = {p["name"]: p["rev"] for p in parse(files["lake-manifest.json"])["packages"] if p["type"] == "git"}
    if (run["exit_code"] != 0 or report["execution_status"] != "PASS" or report["mode"]["offline"]
            or report["checks"]["kernel_replay"] != "PASS" or report["release_identity"] != identity["release"]
            or run["dependency_commits"] != expected_deps or run["toolchain"] != report["toolchain"]
            or run["candidate_release"] != receipt["release"]
            or run["source_archive_sha256"] != receipt["source_archive_sha256"]
            or run["source_sha256_before"] != fingerprint(files)
            or run["source_sha256_after"] != run["source_sha256_before"]
            or run["certificate_sha256"] != sha(evidence["CERTIFICATE.json"])
            or run["log_sha256"] != sha(evidence["certify.log"])):
        raise ValueError("Certification evidence is incomplete, failed or belongs to a different source snapshot")
    for name in ("SST.lean", "THEOREM_REGISTRY.json", METADATA, *[p for p in files if p.startswith("SST/") and p.endswith(".lean")]):
        if name not in hashes:
            raise ValueError(f"Certificate did not cover {name}")
    for name, digest in hashes.items():
        if name not in files or sha(normalized(files[name])) != digest:
            raise ValueError(f"Certificate source digest differs: {name}")
    if not {"kernel-replay.log", "axiom-audit.json"} <= evidence.keys():
        raise ValueError("Raw kernel replay or Lean environment audit is missing")
    modules = re.findall(rb"^replaying (\S+)\s*$", evidence["kernel-replay.log"], re.MULTILINE)
    audit = parse(evidence["axiom-audit.json"])
    axiom_rows = {(d["theorem_id"], d["name"]): sorted(d["axioms"]) for d in audit["declarations"]}
    certified_rows = {(t["id"], d["name"]): d["axioms"] for t in report["theorems"] for d in t["declarations"]}
    if (sorted(m.decode() for m in modules) != report["kernel_modules"]
            or sorted(audit["modules"]) != report["kernel_modules"] or audit["unsafe_declarations"]
            or len(axiom_rows) != len(audit["declarations"]) or axiom_rows != certified_rows):
        raise ValueError("Raw kernel or axiom observations disagree with the certificate")
    return report


def capture_version(command, *, cwd):
    proc = subprocess.run(command, cwd=cwd, capture_output=True, text=True, check=False)
    if proc.returncode:
        raise ValueError(f"Tool version command failed: {command[0]}")
    return proc.stdout.strip()


def pin_numpy():
    from importlib.metadata import version
    return version("numpy")


def pin_scipy():
    from importlib.metadata import version
    return version("scipy")


def requirements_release_text(numpy_version, scipy_version=None):
    lines = [f"numpy=={numpy_version}"]
    if scipy_version is not None:
        lines.append(f"scipy=={scipy_version}")
    return "\n".join(lines) + "\n"


def reuse_dependency_cache(deps, packages):
    if not (deps / "mathlib").is_dir():
        raise ValueError("Dependency cache does not contain Mathlib")
    packages.parent.mkdir(parents=True, exist_ok=True)
    if sys.platform != "win32":
        packages.symlink_to(deps.resolve(), target_is_directory=True)
    else:
        try:
            packages.symlink_to(deps.resolve(), target_is_directory=True)
        except OSError:
            import base64
            literals = ["'" + str(p.resolve()).replace("'", "''") + "'" for p in (packages, deps)]
            script = f"$ErrorActionPreference='Stop'; New-Item -ItemType Junction -Path {literals[0]} -Target {literals[1]} | Out-Null"
            encoded = base64.b64encode(script.encode("utf-16-le")).decode("ascii")
            subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-EncodedCommand", encoded], check=True)


def certify_candidate(candidate, evidence_dir, dependency_cache=None):
    receipt, source_zip, files = read_candidate(candidate)
    evidence_dir = evidence_dir.resolve()
    evidence_dir.mkdir(parents=True, exist_ok=False)
    with TemporaryDirectory(prefix="sst-release-kernel-") as temp:
        work = Path(temp) / "source"
        extract_files(files, work)
        if dependency_cache is not None:
            reuse_dependency_cache(dependency_cache, work / ".lake/packages")
        versions = {"lake": capture_version(["lake", "--version"], cwd=work), "python": platform.python_version(),
                    "python_dependencies": {"numpy": pin_numpy(), "scipy": pin_scipy()}}
        required = files["requirements-release.txt"].decode()
        installed = requirements_release_text(
            versions["python_dependencies"]["numpy"],
            versions["python_dependencies"]["scipy"],
        )
        # Historical SOURCE archives may still pin NumPy only; accept either form.
        numpy_only = requirements_release_text(versions["python_dependencies"]["numpy"]).strip()
        if required.strip() not in {installed.strip(), numpy_only}:
            raise ValueError("Installed Python pins differ from requirements-release.txt")
        command = [sys.executable, "-E", "-B", "Verification/certify.py", "--bootstrap", "--report",
                   str(evidence_dir / "CERTIFICATE.json"), "--evidence-dir", str(evidence_dir)]
        if Path("/usr/bin/time").is_file():
            command = ["/usr/bin/time", "-v", *command]
        start = utc_now()
        start_timer = time.monotonic()
        with (evidence_dir / "certify.log").open("xb") as log:
            run = subprocess.run(command, cwd=work, stdout=log, stderr=subprocess.STDOUT, check=False)
        seconds = round(time.monotonic() - start_timer, 3)
        observed = {name: (work / name).read_bytes() for name in files}
        report_file = evidence_dir / "CERTIFICATE.json"
        report = parse(report_file.read_bytes()) if report_file.is_file() else {}
        report_path = evidence_dir / "certify.log"
        peak = re.search(rb"Maximum resident set size \(kbytes\): (\d+)", report_path.read_bytes())
        lock = parse(files["lake-manifest.json"])
        installed = {}
        for package in lock["packages"]:
            path = work / lock["packagesDir"] / package["name"]
            if package["type"] != "git" or not path.is_dir():
                continue
            installed[package["name"]] = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        evidence = {
            "schema_version": 1, "candidate_release": receipt["release"], "host_os": platform.system(),
            "os_version": platform.platform(), "architecture": platform.machine(), "started_utc": start,
            "ended_utc": utc_now(), "seconds": seconds, "exit_code": run.returncode, "command": command,
            "working_directory": str(work), **versions, "toolchain": report.get("toolchain"),
            "dependency_commits": installed, "cache": "REUSED_PINNED_PACKAGES" if dependency_cache else "NETWORK_BOOTSTRAP",
            "peak_rss_kib": int(peak[1]) if peak else None,
            "source_archive_sha256": sha(source_zip.read_bytes()), "source_sha256_before": receipt["source_sha256"],
            "source_sha256_after": fingerprint(observed), "log_sha256": sha(report_path.read_bytes()),
            "certificate_sha256": sha(report_file.read_bytes()) if report_file.is_file() else None,
        }
        (evidence_dir / "EXECUTION.json").write_bytes(json_bytes(evidence))
        if run.returncode:
            raise ValueError(f"Certification exited {run.returncode}; evidence retained at {evidence_dir}")
        expected = {p["name"]: p["rev"] for p in lock["packages"] if p["type"] == "git"}
        if installed != expected:
            raise ValueError("Installed Lake dependencies differ from the frozen lock")
        return verify_certification(receipt, files, {p.name: p.read_bytes() for p in evidence_dir.iterdir()})

