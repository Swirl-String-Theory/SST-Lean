"""Assemble and verify the source-bound SST-Lean release distribution."""

from pathlib import Path
import math
import os
import platform
import re
import subprocess
import sys
import time
from tempfile import TemporaryDirectory

from certification_report import validate_report
from certify import ROOT, normalized
from export_rc3 import json_bytes, parse, sha
from release_archive import (CORE_KINDS, KINDS, MANIFEST, METADATA, excluded_reason, extract_files,
                             file_record, fingerprint, mathematical_path, member, read_zip,
                             verify_artifact, write_artifact)
from release_history import load_zip
from release_pipeline import (check_source, isolated_python, output_name, pin_numpy, read_candidate,
                              utc_now, verify_certification, version_parts)
from release_policy import verify_release_claims


ACCEPTANCE = "ACCEPTANCE.json"
INDEX = "EXPORT_INDEX.json"
SUMS = "SHA256SUMS.txt"
DOCS = ("CHANGELOG.md", "REPRODUCE.md", "REVIEW.md")
SCIENCE = "EXPLORATORY_NOT_CERTIFIED"
STORY1_LEDGER = "Integration/RC6.3.1_Story1.json"
STORY2_LEDGER = "Integration/RC6.4_Story2.json"
STORY3_LEDGER = "Integration/RC6.5.1_Story3.json"
STORY3_CLOSURE_LEDGER = "Integration/RC6.5.2_Story3.json"
RC7_STORY5_LEDGER = "Integration/RC7_Story5.json"
RC7_NUMERICAL_SCRIPT = "Verification/rc7_finite_core_vorticity_numerical.py"
RC8_NUMERICAL_SCRIPT = "Verification/rc8_story10_numerical.py"
RC8_MODEL_MODULES = (
    "BiotSavartCirculation", "BiotSavartVelocity", "NewtonianKernel", "RubanCoherentStrands",
    "RubanFiniteCoreFieldCertificate", "RubanStrandCurrent", "RubanStrandProfile", "RubanStrandVolume",
)
STORY1_SCRIPT = "Verification/rc63_twist_meridian_sl_numerical.py"
STORY2_SCRIPT = "Verification/rc64_ruban_reach_numerical.py"
STORY3_SCRIPT = "Verification/rc65_ruban_tubular_numerical.py"


def story3_ledger_path(source):
    return next((name for name in (STORY3_CLOSURE_LEDGER, STORY3_LEDGER) if name in source), None)


def numerical_programs(files):
    programs = {"hopf": "Verification/hopf_integral_numerical.py",
                "ruban": "Verification/ruban_self_linking_numerical.py"}
    if STORY1_LEDGER in files:
        programs["ruban_story1"] = STORY1_SCRIPT
    if STORY2_LEDGER in files or STORY2_SCRIPT in files:
        programs["ruban_reach"] = STORY2_SCRIPT
    if story3_ledger_path(files) or STORY3_SCRIPT in files:
        programs["ruban_tubular"] = STORY3_SCRIPT
    if RC7_STORY5_LEDGER in files:
        programs["ruban_finite_core"] = RC7_NUMERICAL_SCRIPT
    if RC8_NUMERICAL_SCRIPT in files:
        programs["rc8_finite_core"] = RC8_NUMERICAL_SCRIPT
    return programs


def _story_endpoint_axioms(ledger, certificates, label):
    required = set(ledger.get("acceptance_requires_endpoints") or [])
    if not required:
        required = {name for endpoints in ledger["proof_endpoints"].values() for name in endpoints}
    hosts = {}
    for host, certificate in certificates.items():
        endpoints = {d["name"]: d["axioms"] for family in certificate["theorems"]
                     if family["id"] == ledger["family"] and family["kernel_checked"] == "KERNEL_CHECKED"
                     for d in family["declarations"] if d["name"] in required}
        if endpoints.keys() != required:
            raise ValueError(f"{host} certificate is missing a kernel-checked {label} endpoint")
        hosts[host] = endpoints
    return hosts


def story1_evidence(source, certificates):
    ledger = parse(source[STORY1_LEDGER])
    hosts = _story_endpoint_axioms(ledger, certificates, "Story 1")
    return {"status": "ACCEPTED", "ledger_sha256": sha(source[STORY1_LEDGER]),
            "endpoint_axioms": hosts, "numerical_suite": "ruban_story1"}


def story2_evidence(source, certificates):
    ledger = parse(source[STORY2_LEDGER])
    hosts = _story_endpoint_axioms(ledger, certificates, "Story 2")
    return {"status": "ACCEPTED", "ledger_sha256": sha(source[STORY2_LEDGER]),
            "endpoint_axioms": hosts, "numerical_suite": "ruban_reach"}


def story3_evidence(source, certificates):
    """Story 3 mathematical acceptance is independent of WORKING_BASELINE_ACCEPTED."""
    path = story3_ledger_path(source)
    ledger = parse(source[path])
    hosts = _story_endpoint_axioms(ledger, certificates, "Story 3")
    status = ledger.get("mathematical_acceptance", "PARTIAL")
    if status == "ACCEPTED" and ledger.get("open"):
        raise ValueError("Story 3 ledger claims ACCEPTED while open obligations remain")
    if status == "ACCEPTED":
        closure = "SST.FiniteCore.rubanTubularSmoothDiffeomorphism_exists"
        if not hosts or any(closure not in endpoint_axioms for endpoint_axioms in hosts.values()):
            raise ValueError("Story 3 acceptance requires a kernel-checked smooth diffeomorphism")
    return {"status": status, "ledger_sha256": sha(source[path]),
            "endpoint_axioms": hosts, "numerical_suite": "ruban_tubular",
            "manifold_level": ledger.get("scope"),
            "working_baseline_is_not_story3_acceptance": True}


def verify_story1(source, certificates, acceptance):
    expected = story1_evidence(source, certificates) if STORY1_LEDGER in source else None
    if acceptance.get("RUBAN_STORY_1") != expected:
        raise ValueError("Ruban Story 1 acceptance differs from the frozen proof evidence")


def verify_story2(source, certificates, acceptance):
    expected = story2_evidence(source, certificates) if STORY2_LEDGER in source else None
    if acceptance.get("RUBAN_STORY_2") != expected:
        raise ValueError("Ruban Story 2 acceptance differs from the frozen proof evidence")


def verify_story3(source, certificates, acceptance):
    expected = story3_evidence(source, certificates) if story3_ledger_path(source) else None
    if acceptance.get("RUBAN_STORY_3") != expected:
        raise ValueError("Ruban Story 3 acceptance differs from the frozen proof evidence")


def rc7_story5_evidence(source, certificates):
    ledger = parse(source[RC7_STORY5_LEDGER])
    endpoints = _story_endpoint_axioms(ledger, certificates, "RC7 Story 5")
    status = ledger["mathematical_acceptance"]
    if status == "ACCEPTED" and (ledger["open"] or not {"Windows", "Linux"} <= endpoints.keys()):
        raise ValueError("RC7 Story 5 requires closed mathematical obligations and Windows/Linux kernel reports")
    return {"status": status, "ledger_sha256": sha(source[RC7_STORY5_LEDGER]),
            "endpoint_axioms": endpoints, "numerical_suite": "ruban_finite_core"}


def verify_rc7_story5(source, certificates, acceptance):
    expected = rc7_story5_evidence(source, certificates) if RC7_STORY5_LEDGER in source else None
    if acceptance.get("RC7_STORY_5") != expected:
        raise ValueError("RC7 Story 5 acceptance differs from the frozen proof evidence")


def diagnostic_model_sources(files, name):
    if name == "rc8_finite_core":
        paths = parse(files[RC7_STORY5_LEDGER])["model_sources"]
        rc8_paths = [f"SST/FiniteCore/{name}.lean" for name in RC8_MODEL_MODULES]
        return {path: sha(files[path]) for path in dict.fromkeys([*paths, *rc8_paths, RC7_NUMERICAL_SCRIPT])}
    ledger = {"ruban_story1": STORY1_LEDGER, "ruban_finite_core": RC7_STORY5_LEDGER}.get(name)
    if ledger is None:
        return None
    return {path: sha(files[path]) for path in parse(files[ledger])["model_sources"]}


def in_temp(files):
    with TemporaryDirectory(prefix="sst-release-python-") as temp:
        return isolated_python(files, Path(temp) / "extracted")


def check_cpu_result(name, result):
    if name == "ruban_story1":
        from rc63_twist_meridian_sl_numerical import validate_report
        validate_report(result)
        return
    if name == "ruban_reach":
        from rc64_ruban_reach_numerical import validate_report
        validate_report(result)
        return
    if name == "ruban_tubular":
        from rc65_ruban_tubular_numerical import validate_report
        validate_report(result)
        return
    if name == "ruban_finite_core":
        from rc7_finite_core_vorticity_numerical import validate_report
        validate_report(result)
        return
    if name == "rc8_finite_core":
        from rc8_story10_evidence import validate_report
        validate_report(result)
        return
    if name == "hopf":
        expected = {"outer_boundary": 0.0, "jacobian_integral": -4 * math.pi,
                    "orientation_reversed_jacobian_integral": 4 * math.pi, "limit": 4 * math.pi}
        if any(not math.isclose(result[field], value, rel_tol=0, abs_tol=1e-8) for field, value in expected.items()):
            raise ValueError("Hopf CPU regression differs from the reference")
        return
    expected_cases = {(width, 1024) for width in (0.01, 0.05, 0.20, 0.80)} | {(0.01, 2048), (0.01, 4096)}
    original = result["samples_per_edge"]
    samples = {(row["width_over_R0"], row["N"]): row["gauss_integral"] for row in original}
    if (name != "ruban" or result["B0"] != 0.154 or len(samples) != len(original) or samples.keys() != expected_cases
            or any(not math.isfinite(number) for number in samples.values())):
        raise ValueError("Ruban CPU benchmark inputs differ from the reference")
    if (any(abs(number + 6) > 1e-4 for (width, n), number in samples.items() if width > 0.01 or n == 4096)
            or not abs(samples[0.01, 4096] + 6) < abs(samples[0.01, 2048] + 6) < abs(samples[0.01, 1024] + 6)):
        raise ValueError("Resolved Ruban CPU regression differs from the reference")


def build_numerical(path, release, files, source_sha, series):
    assets = {}
    runs = {}
    with TemporaryDirectory(prefix="sst-release-numerical-") as temp:
        source = Path(temp) / "source"
        extract_files(files, source)
        for key, script in numerical_programs(files).items():
            command = [sys.executable, "-E", "-B", script]
            started = time.monotonic()
            execution = subprocess.run(command, cwd=source, capture_output=True, check=False)
            if execution.returncode:
                raise ValueError(f"{script} failed: {execution.stderr.decode(errors='replace')}")
            check_cpu_result(key, parse(execution.stdout))
            assets[f"cpu/{key}.json"] = member(execution.stdout, "numerical", release)
            if execution.stderr:
                assets[f"cpu/{key}.stderr.log"] = member(execution.stderr, "numerical", release)
            runs[key] = {"exit_code": execution.returncode, "command": command, "working_directory": str(source),
                         "seconds": round(time.monotonic() - started, 3), "sha256": sha(execution.stdout),
                         "source_sha256": sha(files[script])}
            model_hashes = diagnostic_model_sources(files, key)
            if model_hashes is not None:
                runs[key]["model_sources_sha256"] = model_hashes
    report = {"release": release, "source_sha256": source_sha, "status": "PASS", "backend": "reference CPU binary64",
              "machine": platform.machine(), "os": platform.platform(), "python": platform.python_version(),
              "numpy": pin_numpy(), "thresholds": {"hopf_absolute": 1e-8, "ruban_resolved_absolute": 1e-4},
              "intel_arc": "NOT_RUN", "cuda": "NOT_RUN", "physical_validation": "NOT_RUN", "runs": runs}
    assets["NUMERICAL_STATUS.json"] = member(json_bytes(report), "numerical", release)
    references = [name for name in files if name in {"Integration/LegacyTrefoilSources.json",
                  "Integration/RubanT023GeometryCertificate.json", "Integration/WorkbenchReadOnlyBaseline_v0.3.1-rc2.json"}
                  or name.endswith("/PACKAGE_PIN.json")]
    for name in references:
        assets["provenance/" + name] = member(files[name], "reference", release, provenance="pinned SOURCE record")
    external = external_references(files, references)
    assets["EXTERNAL_DATA.json"] = member(json_bytes(external), "reference", release)
    for older in ("RC3", "RC4", "RC5", "RC6"):
        past = sorted((series / older).glob("*_NUMERICAL_EVIDENCE.zip"))
        for archive in past:
            for name, raw in load_zip(archive).items():
                if any(token in name.lower() for token in ("hopf", "ruban", "quadrature", "route-b", "bem")):
                    assets[f"historical/{older}/{name}"] = member(raw, "historical", f"v0.3.1-{older}", False,
                                                                archive.name)
    return write_artifact(path, release, "NUMERICAL_EVIDENCE", assets)


def external_references(files, references):
    pins = parse(files["Integration/LegacyTrefoilSources.json"])
    archived = []
    for name in sorted(p for p in files if p.startswith("Integration/ReleaseCandidates/") and p.endswith("_EXTERNAL_DATA.json")):
        archived.extend(parse(files[name])["verified_original_archives"])
    for row in archived:
        pin = pins["archives"][row["id"]]
        if row["file"] != pin["file"] or row["sha256"] != pin["sha256"] or row["bytes"] <= 0:
            raise ValueError("External data entry differs from its source pin")
    return {"schema_version": 1, "included_external_datasets": [], "required_for_default_build": [],
            "reference_ledgers": references, "legacy_input_pins": pins, "external_originals": archived,
            "workbench_status": "REFERENCE_ONLY",
            "availability_for_offline_reconstruction": "NOT_RUN",
            "note": "The CPU regressions construct their samples from SOURCE. Original datasets and Workbench inputs are not redistributed. The source ledgers record available names, digests, locators, input parameters and versions."}


def read_runs(receipt, files, evidence_dirs):
    records = {}
    certificates = {}
    for folder in evidence_dirs:
        assets = {path.name: path.read_bytes() for path in folder.iterdir() if path.is_file()}
        run = parse(assets["EXECUTION.json"])
        host = run["host_os"]
        if host not in {"Windows", "Linux", "Darwin"} or host in records:
            raise ValueError(f"Expected one selected certification per named host: {host}")
        if run["exit_code"] == 0:
            certificates[host] = verify_certification(receipt, files, assets)
        elif (run["candidate_release"] != receipt["release"]
              or run["source_archive_sha256"] != receipt["source_archive_sha256"]
              or run["source_sha256_before"] != receipt["source_sha256"]
              or run["log_sha256"] != sha(assets["certify.log"])):
            raise ValueError(f"Failed attempt does not belong to this candidate: {host}")
        records[host] = {f"runs/{host}/{name}": member(raw, "certification", receipt["release"], host in certificates,
                         "observed execution against the frozen SOURCE archive") for name, raw in assets.items()}
    if not certificates:
        raise ValueError("Publication requires a fresh, source-bound passing kernel certification")
    for report in certificates.values():
        reference = next(iter(certificates.values()))
        for key in ("gates", "theorems", "kernel_modules", "local_sha256_lf", "formal_integrity_counts"):
            if report[key] != reference[key]:
                raise ValueError(f"Independent certificates disagree about {key}")
    return records, certificates


def historical_certification(series, release, files):
    assets = {}
    observations = {"EulerBridge": "NOT_RUN", "upstream_Comparator": "NOT_RUN"}
    bridge = [name for name in files if name.startswith("EulerBridge/")]
    pins = parse(files["EulerBridge/lake-manifest.json"])
    assets["OPTIONAL_VERIFICATION.json"] = member(json_bytes({"status": observations,
        "eulerbridge_inventory": {name: file_record(files[name]) for name in bridge},
        "eulerbridge_lake_lock": pins, "note": "Historical run logs retain their original release identity."}),
        "certification", release)
    for older in ("RC4", "RC6"):
        for path in (series / older).glob("*_CERTIFICATION_EVIDENCE.zip"):
            for name, raw in load_zip(path).items():
                if name.endswith((".log", ".json", ".md")) and any(t in name.lower() for t in
                        ("baseline", "oom", "eulerbridge", "comparator", "dependency-map")):
                    assets[f"historical/{older}/{name}"] = member(raw, "historical", f"v0.3.1-{older}", False, path.name)
    failures = series / "Experiments" / version_parts(release)[1]
    for path in sorted(failures.glob("**/*")):
        if path.is_file() and path.name in {"README.md", "certify.log", "EXECUTION.json", "CERTIFICATE.json"}:
            relative = path.relative_to(failures).as_posix()
            assets["rejected-attempts/" + relative] = member(
                path.read_bytes(), "historical", release, False, "failed candidate run; excluded from accepted evidence")
    return assets


def make_docs(receipt, files):
    release = receipt["release"]
    scope = receipt["scope"]
    metadata = parse(files[METADATA])
    change = f"# {release} — {scope}\n\nParent {receipt['parent']}.\n\n"
    if release == "v0.3.1-RC6.2":
        change += ("The RC6.1-remediation snapshot adds the exact native Ruban reference-ribbon self-linking "
                   "value −6 and six registered declarations beyond RC6.1. This release adds the unified "
                   "packaging, fresh certification and isolated source and reviewer regressions.\n")
    else:
        change += f"Release class: {receipt['kind']}. Frozen mathematical SHA-256: {metadata['mathematical_sha256']}.\n"
    if STORY1_LEDGER in files:
        change += ("\nThe equal-arclength Ruban ribbon now realizes the native twist plus the winding and "
                   "the Gauss self-linking value m − 6. ACCEPTANCE.json records Story 1 and the "
                   "certified endpoints. The numerical archive contains the full CPU diagnostics.\n")
    reproduction = ("# Reproduce the release\n\nExtract SOURCE into a clean directory. Install the toolchain named in "
                    "lean-toolchain and use Python 3.12 or newer with requirements-release.txt. Execute "
                    "python -B Verification/certify.py --bootstrap --report <out>/CERTIFICATE.json "
                    "--evidence-dir <out> to build and replay the default library. Run the wrapper's "
                    "--test-isolated on SOURCE and REVIEW to check the Python regressions. Network or "
                    "prepopulated exact dependency caches are required. Offline reconstruction has status NOT_RUN. "
                    "EulerBridge has its own instructions and locks.\n")
    if not any(name in files for name in ("LICENSE", "COPYING")):
        reproduction += "\nNo standalone SST-Lean license file was available in the frozen source. Preserve existing attributions and consult the release owner about redistribution.\n"
    review = ("# Independent review\n\nStart with ACCEPTANCE.json, the theorem registry and the appropriate "
              "obligation ledgers. Certification logs and CPU numerical evidence identify their execution scope "
              "and origin. SOURCE, CERTIFICATION_EVIDENCE and NUMERICAL_EVIDENCE in COMPLETE are authoritative. "
              "The standalone REVIEW has all source and the selected latest observations. Consult "
              "Integration/RELEASE_PACKAGING_STANDARD.md for manifest coverage and external dependencies.\n")
    return dict(zip(DOCS, (change.encode(), reproduction.encode(), review.encode()), strict=True))


def verify_acceptance(record, expected_release, reports, scope):
    required_true = ("ARCHIVE_INTEGRITY", "SOURCE_INTEGRITY", "ISOLATED_PYTHON_REGRESSIONS", "LEAN_BUILD",
                     "KERNEL_REPLAY", "AXIOM_AUDIT", "REGISTRY_AUDIT", "NUMERICAL_VALIDATION")
    if (record["release"] != expected_release or record["scope"] != scope
            or any(record[key] != "PASS" for key in required_true)
            or record["WORKING_BASELINE_ACCEPTED"] is not True or record["RELEASE_QUALIFIED"] is not False
            or record["SCIENTIFIC_VALIDATION"] != "NOT_RUN" or record["EULERBRIDGE_VERIFICATION"] != "NOT_RUN"
            or record["UPSTREAM_COMPARATOR"] != "NOT_RUN" or record["offline_reconstruction"] != "NOT_RUN"
            or record["scientific_status"] != SCIENCE
            or any(report["gates"] != record["gates"] for report in reports)):
        raise ValueError("Acceptance flags differ from the evidence or upgrade scientific status")
    if any(record["gates"][gate]["status"] != "NOT_RUN" for gate in ("G7", "G8", "G9")):
        raise ValueError("Unexecuted scientific gates are marked as run")
    if "FORMAL_RELEASE_QUALIFIED" in record:
        verify_release_claims(record, record["FORMAL_RELEASE_QUALIFIED"])


def verify_runs(payload, binding, files, acceptance):
    certificates = {}
    for host in ("Windows", "Linux", "Darwin"):
        prefix = f"runs/{host}/"
        run = {n.removeprefix(prefix): raw for n, raw in payload.items() if n.startswith(prefix)}
        actual = "NOT_RUN"
        if run:
            observed = parse(run["EXECUTION.json"])
            if observed["host_os"] != host:
                raise ValueError("Evidence stored under the wrong host")
            if observed["exit_code"] == 0:
                certificates[host] = verify_certification(binding, files, run)
                actual = "PASS"
            else:
                if (observed["source_archive_sha256"] != binding["source_archive_sha256"]
                        or observed["log_sha256"] != sha(run["certify.log"])):
                    raise ValueError("Failed certification log differs from its execution record")
                actual = "FAIL"
        if acceptance["PLATFORM_CERTIFICATION"][host] != actual:
            raise ValueError("Platform certification flag differs from evidence")
    if not certificates:
        raise ValueError("No current passing certification")
    for name in ("source_sha256", "source_archive_sha256"):
        if acceptance[name] != binding[name]:
            raise ValueError("Acceptance identity differs from the certification binding")
    return certificates


def verify_review(files, manifest):
    source = {name: raw for name, raw in files.items() if manifest["files"][name]["role"] == "source"}
    source_identity = check_source(source)
    binding = parse(files["CERTIFICATION_BINDING.json"])
    acceptance = parse(files[ACCEPTANCE])
    if (binding["release"] != manifest["release"] or binding["source_release"] != source_identity["release"]
            or fingerprint(source) != binding["source_sha256"]):
        raise ValueError("REVIEW differs from its frozen SOURCE")
    certificates = verify_runs(files, binding, source, acceptance)
    verify_acceptance(acceptance, manifest["release"], certificates.values(), binding["scope"])
    verify_numerical(files, binding, source)
    verify_story1(source, certificates, acceptance)
    verify_story2(source, certificates, acceptance)
    verify_story3(source, certificates, acceptance)
    verify_rc7_story5(source, certificates, acceptance)
    return source


def verify_numerical(payload, binding, source):
    numerical = parse(payload["NUMERICAL_STATUS.json"])
    programs = numerical_programs(source)
    if (numerical["source_sha256"] != binding["source_sha256"] or numerical["release"] != binding["release"]
            or numerical["status"] != "PASS" or numerical["intel_arc"] != "NOT_RUN"
            or numerical["cuda"] != "NOT_RUN" or numerical["physical_validation"] != "NOT_RUN"
            or numerical["runs"].keys() != programs.keys()):
        raise ValueError("Numerical evidence flags or source binding differ")
    for name, run in numerical["runs"].items():
        if run["exit_code"] != 0 or run["sha256"] != sha(payload[f"cpu/{name}.json"]):
            raise ValueError("Numerical result differs from the execution record")
        script = programs[name]
        if ("source_sha256" in run or STORY1_LEDGER in source) and run.get("source_sha256") != sha(source[script]):
            raise ValueError("Numerical runner hash differs from the frozen SOURCE")
        model_hashes = diagnostic_model_sources(source, name)
        if model_hashes is not None:
            if (run["command"][-1] != script or run["seconds"] <= 0
                    or run["model_sources_sha256"] != model_hashes):
                raise ValueError("Ruban diagnostics are not bound to the executed command and model")
        check_cpu_result(name, parse(payload[f"cpu/{name}.json"]))


def validate_components(parts, release):
    source, source_manifest, _ = verify_artifact(parts["SOURCE"], "SOURCE")
    identity = check_source(source)
    cert, _, _ = verify_artifact(parts["CERTIFICATION_EVIDENCE"], "CERTIFICATION_EVIDENCE", release)
    numeric, _, _ = verify_artifact(parts["NUMERICAL_EVIDENCE"], "NUMERICAL_EVIDENCE", release)
    acceptance = parse(cert[ACCEPTANCE])
    binding = parse(cert["CERTIFICATION_BINDING.json"])
    if (binding["release"] != release or source_manifest["release"] != identity["release"]
            or source_manifest["release"] != binding["source_release"]
            or binding["source_archive_sha256"] != sha(parts["SOURCE"]) or binding["source_sha256"] != fingerprint(source)):
        raise ValueError("Authoritative components do not share the frozen SOURCE identity")
    if identity["release"] != release and (version_parts(release)[3] != "certification"
            or version_parts(release)[2] != version_parts(identity["release"])[2]):
        raise ValueError("Only a certification revision can refer to an earlier SOURCE identity")
    certificates = verify_runs(cert, binding, source, acceptance)
    verify_acceptance(acceptance, release, certificates.values(), binding["scope"])
    verify_numerical(numeric, binding, source)
    verify_story1(source, certificates, acceptance)
    verify_story2(source, certificates, acceptance)
    verify_story3(source, certificates, acceptance)
    verify_rc7_story5(source, certificates, acceptance)
    for label in ("source", "review"):
        info = parse(cert[f"isolation/{label}.json"])
        log = cert[f"isolation/{label}.log"]
        if (info["status"] != "PASS" or info["exit_code"] != 0 or info["tests"] != acceptance["PYTHON_TESTS"][label]
                or info["log_sha256"] != sha(log)):
            raise ValueError("Isolation receipt differs from acceptance or actual log")
    return source, cert, numeric, certificates


def verify_zip(path):
    files, manifest, _ = verify_artifact(path)
    kind, release = manifest["kind"], manifest["release"]
    is_checkpoint = release.endswith("-CHECKPOINT-B")
    if kind == "SOURCE":
        if is_checkpoint and "RC8_CHECKPOINT_B_SCOPE.json" in files:
            _verify_research_checkpoint_source(files)
        elif check_source(files)["release"] != release:
            raise ValueError("SOURCE manifest has a different release identity")
    elif kind == "REVIEW":
        if is_checkpoint and "RC8_CHECKPOINT_B_SCOPE.json" in files:
            _verify_research_checkpoint_review(files, manifest)
        else:
            verify_review(files, manifest)
    elif kind == "COMPLETE":
        expected = {output_name(release, name) for name in CORE_KINDS}
        if files.keys() != expected | {METADATA, ACCEPTANCE, *DOCS}:
            raise ValueError("COMPLETE must contain exactly the three authoritative components and release documents")
        parts = {name: files[output_name(release, name)] for name in CORE_KINDS}
        if is_checkpoint:
            source, _, _, _, _, math_fp, _ = _validate_research_checkpoint_components(parts, release)
            release_metadata = parse(files[METADATA])
            if (release_metadata["release"] != release
                    or release_metadata["mathematical_sha256"] != math_fp
                    or release_metadata.get("RELEASE_QUALIFIED") is not False):
                raise ValueError("COMPLETE documents differ from the authoritative checkpoint components")
        else:
            source, cert, _, _ = validate_components(parts, release)
            release_metadata = parse(files[METADATA])
            if (files[ACCEPTANCE] != cert[ACCEPTANCE] or release_metadata["release"] != release
                    or release_metadata["mathematical_sha256"] != parse(source[METADATA])["mathematical_sha256"]):
                raise ValueError("COMPLETE documents differ from the authoritative components")
    return files, manifest


def directory_hashes(directory):
    return "".join(f"{sha(p.read_bytes())}  {p.name}\n" for p in sorted(directory.iterdir())
                   if p.is_file() and p.name != SUMS).encode("ascii")


def _verify_research_checkpoint_source(files):
    if "RC8_CHECKPOINT_B_SCOPE.json" not in files:
        raise ValueError("Checkpoint SOURCE is missing RC8_CHECKPOINT_B_SCOPE.json")
    required = {"SST.lean", "THEOREM_REGISTRY.json", "CANON_MAPPING.json", "AXIOMS.md",
                "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                "EulerBridge/lean-toolchain", "EulerBridge/lake-manifest.json"}
    missing = required - files.keys()
    if missing:
        raise ValueError(f"Missing required checkpoint SOURCE files: {sorted(missing)}")
    manifest = parse(files["lake-manifest.json"])
    bridge = parse(files["EulerBridge/lake-manifest.json"])
    root_math = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    target = next(p["rev"] for p in bridge["packages"] if p["name"] == "mathlib")
    if root_math != target or files["lean-toolchain"].strip() != files["EulerBridge/lean-toolchain"].strip():
        raise ValueError("Checkpoint SOURCE pins different Lean or Mathlib versions across root and EulerBridge")
    for lock in (manifest, bridge):
        for package in lock["packages"]:
            if package["type"] == "git" and not re.fullmatch(r"[0-9a-f]{40}", package["rev"]):
                raise ValueError(f"Unpinned package in checkpoint Lake lock: {package['name']}")
    core = {name: raw for name, raw in files.items() if name != "RC8_CHECKPOINT_B_SCOPE.json"}
    return core, fingerprint(core), fingerprint(files, mathematical_path), sha(files["RC8_CHECKPOINT_B_SCOPE.json"])


def _verify_research_checkpoint_runs(payload, source, core_fp, scope_sha, expected_cert_hashes=None):
    certificates = {}
    for host in ("Windows", "Linux", "Darwin"):
        prefix = f"runs/{host}/"
        run = {n.removeprefix(prefix): raw for n, raw in payload.items() if n.startswith(prefix)}
        if not run:
            continue
        if not {"EXECUTION.json", "CERTIFICATE.json", "certify.log", "kernel-replay.log",
                "axiom-audit.json"} <= run.keys():
            raise ValueError(f"Incomplete checkpoint certification run for {host}")
        observed = parse(run["EXECUTION.json"])
        report = parse(run["CERTIFICATE.json"])
        validate_report(report)
        if (observed.get("exit_code") != 0 or observed.get("execution_status") != "PASS"
                or report["execution_status"] != "PASS" or report["mode"]["offline"]
                or report["checks"]["kernel_replay"] != "PASS"
                or observed.get("certificate_sha256") != sha(run["CERTIFICATE.json"])
                or observed.get("source_fingerprint_before") != core_fp
                or observed.get("source_fingerprint_after") != core_fp
                or observed.get("checkpoint_b_scope_sha256") != scope_sha):
            raise ValueError(f"Checkpoint certification binding failed for {host}")
        if expected_cert_hashes is not None and expected_cert_hashes.get(host) != sha(run["CERTIFICATE.json"]):
            raise ValueError(f"Checkpoint certificate hash differs from index for {host}")
        hashes = report["local_sha256_lf"]
        for name in ("SST.lean", "THEOREM_REGISTRY.json",
                     *[p for p in source if p.startswith("SST/") and p.endswith(".lean")]):
            if name not in hashes:
                raise ValueError(f"Checkpoint certificate did not cover {name}")
        for name, digest in hashes.items():
            if name not in source or sha(normalized(source[name])) != digest:
                raise ValueError(f"Checkpoint certificate source digest differs: {name}")
        modules = re.findall(rb"^replaying (\S+)\s*$", run["kernel-replay.log"], re.MULTILINE)
        audit = parse(run["axiom-audit.json"])
        axiom_rows = {(d["theorem_id"], d["name"]): sorted(d["axioms"]) for d in audit["declarations"]}
        certified_rows = {(t["id"], d["name"]): d["axioms"] for t in report["theorems"] for d in t["declarations"]}
        if (sorted(m.decode() for m in modules) != report["kernel_modules"]
                or sorted(audit["modules"]) != report["kernel_modules"] or audit["unsafe_declarations"]
                or len(axiom_rows) != len(audit["declarations"]) or axiom_rows != certified_rows):
            raise ValueError(f"Checkpoint raw kernel or axiom observations disagree with certificate for {host}")
        certificates[host] = report
    if not certificates:
        raise ValueError("No passing checkpoint certification runs found")
    if expected_cert_hashes is not None and set(certificates.keys()) != set(expected_cert_hashes.keys()):
        raise ValueError("Checkpoint certified platforms differ from export index")
    reference = next(iter(certificates.values()))
    for report in certificates.values():
        for key in ("gates", "theorems", "kernel_modules", "local_sha256_lf", "formal_integrity_counts"):
            if report[key] != reference[key]:
                raise ValueError(f"Independent checkpoint certificates disagree about {key}")
    return certificates


def _validate_research_checkpoint_components(parts, inner_release, expected_cert_hashes=None):
    source, _, _ = verify_artifact(parts["SOURCE"], "SOURCE", inner_release)
    _, core_fp, math_fp, scope_sha = _verify_research_checkpoint_source(source)
    cert, _, _ = verify_artifact(parts["CERTIFICATION_EVIDENCE"], "CERTIFICATION_EVIDENCE", inner_release)
    numeric, _, _ = verify_artifact(parts["NUMERICAL_EVIDENCE"], "NUMERICAL_EVIDENCE", inner_release)
    binding = parse(cert["CERTIFICATION_BINDING.json"])
    if (binding["release"] != inner_release or binding["source_release"] != inner_release
            or binding["source_archive_sha256"] != sha(parts["SOURCE"])
            or binding["source_sha256"] != core_fp):
        raise ValueError("Checkpoint authoritative components do not share the frozen SOURCE identity")
    certificates = _verify_research_checkpoint_runs(cert, source, core_fp, scope_sha, expected_cert_hashes)
    verify_numerical(numeric, binding, source)
    info = parse(cert["isolation/source.json"])
    log = cert["isolation/source.log"]
    if info["status"] != "PASS" or info["exit_code"] != 0 or info["log_sha256"] != sha(log):
        raise ValueError("Checkpoint SOURCE isolation receipt differs from actual log")
    return source, cert, numeric, certificates, core_fp, math_fp, info["tests"]


def _verify_research_checkpoint_review(files, manifest):
    source = {name: raw for name, raw in files.items() if manifest["files"][name]["role"] == "source"}
    _, core_fp, _, scope_sha = _verify_research_checkpoint_source(source)
    binding = parse(files["CERTIFICATION_BINDING.json"])
    if (binding["release"] != manifest["release"] or binding["source_release"] != manifest["release"]
            or binding["source_sha256"] != core_fp):
        raise ValueError("Checkpoint REVIEW differs from its frozen SOURCE binding")
    _verify_research_checkpoint_runs(files, source, core_fp, scope_sha)
    verify_numerical(files, binding, source)
    info = parse(files["isolation/review.json"])
    log = files["isolation/review.log"]
    if info["status"] != "PASS" or info["exit_code"] != 0 or info["log_sha256"] != sha(log):
        raise ValueError("Checkpoint REVIEW isolation receipt differs from actual log")
    return source, info["tests"]


def _check_historical_promoted_research_package(directory, index):
    version = index["release"]
    if (index.get("WORKING_BASELINE_ACCEPTED") is not False or index.get("RELEASE_QUALIFIED") is not False
            or index.get("scientific_status") != SCIENCE):
        raise ValueError("Historical research package cannot upgrade baseline acceptance or scientific status")
    allocation = parse((directory / "ALLOCATION.json").read_bytes())
    release_metadata = parse((directory / METADATA).read_bytes())
    acceptance = parse((directory / ACCEPTANCE).read_bytes())
    receipt_raw = (directory / "CHECKPOINT_B_RECEIPT.json").read_bytes()
    receipt_sha = sha(receipt_raw)
    inner_release = index["promoted_from"]["identity"]
    if (allocation.get("allocation") != "ALLOCATED_SERIES_PACKAGE" or allocation.get("release") != version
            or allocation.get("WORKING_BASELINE_ACCEPTED") is not False
            or allocation.get("RELEASE_QUALIFIED") is not False
            or allocation.get("component_archives_byte_identical_to_checkpoint_b") is not True
            or allocation.get("checkpoint_b_receipt_sha256") != receipt_sha
            or index["promoted_from"].get("receipt_sha256") != receipt_sha
            or release_metadata.get("checkpoint_b_receipt_sha256") != receipt_sha
            or release_metadata.get("promoted_from") != inner_release
            or release_metadata.get("release") != version):
        raise ValueError("Historical promoted research package allocation or receipt binding differs")
    raw_parts = {}
    omitted_manifest_hashes = []
    for kind in KINDS:
        archive = directory / output_name(version, kind)
        raw = archive.read_bytes()
        files, _, manifest_sha = verify_artifact(raw, kind, inner_release)
        raw_parts[kind] = raw
        expected_slot = {**file_record(raw), "file": archive.name, "members": len(files) + 1}
        slot = index["archives"][kind]
        if "manifest_sha256" in slot:
            expected_slot["manifest_sha256"] = manifest_sha
        else:
            omitted_manifest_hashes.append(kind)
        if slot != expected_slot:
            raise ValueError(f"Export index differs from {archive.name}")
    source, _, _, reports, core_fp, math_fp, source_tests = _validate_research_checkpoint_components(
        raw_parts, inner_release, index["certificate_sha256"]
    )
    review_files, review_manifest, _ = verify_artifact(raw_parts["REVIEW"], "REVIEW", inner_release)
    review_source, review_tests = _verify_research_checkpoint_review(review_files, review_manifest)
    if review_source != source:
        raise ValueError("Checkpoint REVIEW source files differ from authoritative SOURCE")
    complete_files, _ = verify_zip(directory / output_name(version, "COMPLETE"))
    if any(complete_files[output_name(inner_release, kind)] != raw_parts[kind] for kind in CORE_KINDS):
        raise ValueError("Checkpoint COMPLETE embeds component ZIPs differing from outer archives")
    for name in ("REPRODUCE.md", "REVIEW.md"):
        if (directory / name).read_bytes() != complete_files[name] or (directory / name).read_bytes() != review_files[name]:
            raise ValueError(f"Checkpoint distributable document differs: {name}")
    for name in (ACCEPTANCE, "CHANGELOG.md"):
        if complete_files[name] != review_files[name]:
            raise ValueError(f"Checkpoint COMPLETE and REVIEW disagree on {name}")
    receipt = parse((directory / "ISOLATION_FINAL.json").read_bytes())
    if (receipt["review_sha256"] != index["archives"]["REVIEW"]["sha256"] or receipt["status"] != "PASS"
            or receipt["log_sha256"] != sha((directory / "ISOLATION_FINAL.log").read_bytes())
            or receipt["tests"] != review_tests):
        raise ValueError("Final REVIEW isolation receipt differs")
    registry = parse(source["THEOREM_REGISTRY.json"])
    declarations = sum(len(t["declarations"]) for t in registry["theorems"])
    report = next(iter(reports.values()))
    if (index["source_sha256"] != core_fp or index["mathematical_sha256"] != math_fp
            or index["declarations"] != declarations or index["kernel_modules"] != len(report["kernel_modules"])
            or index["python_tests"] != {"source": source_tests, "review": review_tests}):
        raise ValueError("Promoted research export index counts or fingerprints differ from components")
    expected_platforms = {host: ("PASS" if host in reports else "NOT_RUN") for host in ("Windows", "Linux", "Darwin")}
    if (acceptance.get("release") != version or acceptance.get("source_sha256") != core_fp
            or acceptance.get("source_archive_sha256") != index["archives"]["SOURCE"]["sha256"]
            or acceptance.get("WORKING_BASELINE_ACCEPTED") is not False
            or acceptance.get("RELEASE_QUALIFIED") is not False
            or acceptance.get("scientific_status") != SCIENCE
            or acceptance.get("SCIENTIFIC_VALIDATION") != "NOT_RUN"
            or acceptance.get("EULERBRIDGE_VERIFICATION") != "NOT_RUN"
            or acceptance.get("UPSTREAM_COMPARATOR") != "NOT_RUN"
            or acceptance.get("offline_reconstruction") != "NOT_RUN"
            or acceptance.get("g7_g8_g9") != "NOT_RUN"
            or acceptance.get("PLATFORM_CERTIFICATION") != expected_platforms
            or acceptance.get("PYTHON_TESTS") != {"source": source_tests, "review": review_tests}
            or any(acceptance.get(key) != "PASS" for key in (
                "ARCHIVE_INTEGRITY", "SOURCE_INTEGRITY", "ISOLATED_PYTHON_REGRESSIONS",
                "LEAN_BUILD", "KERNEL_REPLAY", "AXIOM_AUDIT", "REGISTRY_AUDIT", "NUMERICAL_VALIDATION"))):
        raise ValueError("Promoted research acceptance flags differ from verified evidence")
    residuals = []
    if omitted_manifest_hashes:
        residuals.append(f"EXPORT_INDEX omits manifest_sha256 on {omitted_manifest_hashes}")
    residuals.append("Inner component manifests retain pre-promotion identity " + inner_release)
    residuals.append("EXECUTION.json pins pre-package SOURCE zip digest; bound via 327-file content fingerprint and scope digest")
    return {**index, "verification_mode": "historical_research_package_promoted", "packaging_residuals": residuals}


def _check_historical_linux_only_research_package(directory, index):
    version = index["release"]
    if (index.get("WORKING_BASELINE_ACCEPTED") is not False or index.get("RELEASE_QUALIFIED") is not False
            or index.get("scientific_status") != SCIENCE
            or index.get("release_allocation") != "ALLOCATED_SERIES_PACKAGE"):
        raise ValueError("Historical Linux-only research package cannot upgrade acceptance or scientific status")
    allocation = parse((directory / "ALLOCATION.json").read_bytes())
    acceptance = parse((directory / ACCEPTANCE).read_bytes())
    release_metadata = parse((directory / METADATA).read_bytes())
    if (allocation.get("allocation") != "ALLOCATED_SERIES_PACKAGE" or allocation.get("release") != version
            or allocation.get("WORKING_BASELINE_ACCEPTED") is not False
            or allocation.get("RELEASE_QUALIFIED") is not False
            or release_metadata.get("release") != version):
        raise ValueError("Historical Linux-only allocation or release metadata differs")
    raw_parts = {}
    parsed_parts = {}
    residuals = []
    missing_manifests = []
    index_missing = []
    for kind in KINDS:
        archive = directory / output_name(version, kind)
        raw = archive.read_bytes()
        raw_parts[kind] = raw
        slot = index["archives"][kind]
        if kind == "SOURCE":
            files, _, manifest_sha = verify_artifact(raw, "SOURCE", version)
            parsed_parts[kind] = files
            expected_slot = {**file_record(raw), "file": archive.name}
            if "members" in slot:
                expected_slot["members"] = len(files) + 1
            else:
                index_missing.append("SOURCE.members")
            if "manifest_sha256" in slot:
                expected_slot["manifest_sha256"] = manifest_sha
            else:
                index_missing.append("SOURCE.manifest_sha256")
            if slot != expected_slot:
                raise ValueError(f"Export index differs from {archive.name}")
        else:
            files = read_zip(raw)
            member_count = len(files)
            manifest_sha = None
            if MANIFEST in files:
                files, _, manifest_sha = verify_artifact(raw, kind, version)
                member_count = len(files) + 1
            else:
                missing_manifests.append(kind)
            parsed_parts[kind] = files
            expected_slot = {**file_record(raw), "file": archive.name, "members": member_count}
            if "manifest_sha256" in slot:
                expected_slot["manifest_sha256"] = manifest_sha
            else:
                index_missing.append(f"{kind}.manifest_sha256")
            if slot != expected_slot:
                raise ValueError(f"Export index differs from {archive.name}")
    source = parsed_parts["SOURCE"]
    identity = check_source(source)
    source_fp = fingerprint(source)
    if (identity["release"] != version or index.get("source_sha256") != source_fp
            or index.get("source_archive_sha256") != index["archives"]["SOURCE"]["sha256"]):
        raise ValueError("Historical Linux-only SOURCE identity or fingerprint differs")
    cert = parsed_parts["CERTIFICATION_EVIDENCE"]
    candidate = parse(cert["CANDIDATE.json"])
    if (candidate.get("release") != version or candidate.get("source_release") != version
            or candidate.get("source_file") != output_name(version, "SOURCE")
            or candidate.get("source_archive_sha256") != index["archives"]["SOURCE"]["sha256"]
            or candidate.get("source_sha256") != source_fp):
        raise ValueError("Historical Linux-only CANDIDATE binding differs from frozen SOURCE")
    linux_run = {n.removeprefix("runs/Linux/"): raw for n, raw in cert.items() if n.startswith("runs/Linux/")}
    if not linux_run:
        raise ValueError("Historical Linux-only certification run is missing")
    report = verify_certification(candidate, source, linux_run)
    linux_cert_sha = sha(linux_run["CERTIFICATE.json"])
    if (index.get("certificate_sha256") != {"Linux": linux_cert_sha}
            or index.get("kernel_modules") != len(report["kernel_modules"])
            or index.get("certification_status") != report["execution_status"]):
        raise ValueError("Historical Linux-only export index disagrees with verified Linux certificate")
    numeric = parsed_parts["NUMERICAL_EVIDENCE"]
    num_status = parse(numeric["NUMERICAL_STATUS.json"])
    if num_status.get("release") != version:
        raise ValueError("Historical Linux-only NUMERICAL_STATUS release differs")
    for name, raw in numeric.items():
        if name.startswith("Integration/") and name in source and raw != source[name]:
            raise ValueError(f"Historical Linux-only numerical ledger differs from SOURCE: {name}")
    complete = parsed_parts["COMPLETE"]
    review = parsed_parts["REVIEW"]
    for kind in (*CORE_KINDS, "REVIEW"):
        if complete.get(output_name(version, kind)) != raw_parts[kind]:
            raise ValueError(f"Historical Linux-only COMPLETE archive differs from {kind}")
    for name in (ACCEPTANCE, METADATA, *DOCS):
        outer = (directory / name).read_bytes()
        if complete.get(name) != outer or review.get(name) != outer:
            raise ValueError(f"Historical Linux-only distributable document differs: {name}")
    if (acceptance.get("release") != version or acceptance.get("source_sha256") != source_fp
            or acceptance.get("source_archive_sha256") != index["archives"]["SOURCE"]["sha256"]
            or acceptance.get("linux_certificate_sha256") != linux_cert_sha
            or acceptance.get("kernel_modules") != len(report["kernel_modules"])
            or acceptance.get("WORKING_BASELINE_ACCEPTED") is not False
            or acceptance.get("RELEASE_QUALIFIED") is not False
            or acceptance.get("scientific_status") != SCIENCE
            or acceptance.get("SCIENTIFIC_VALIDATION") != "NOT_RUN"
            or acceptance.get("EULERBRIDGE_VERIFICATION") != "NOT_RUN"
            or acceptance.get("UPSTREAM_COMPARATOR") != "NOT_RUN"
            or acceptance.get("g7_g8_g9") != "NOT_RUN"
            or acceptance.get("final_certificate") != "LINUX_ONLY_ISSUED"
            or acceptance.get("PLATFORM_CERTIFICATION") != {"Darwin": "NOT_RUN", "Linux": "PASS", "Windows": "NOT_RUN"}):
        raise ValueError("Historical Linux-only acceptance flags differ from verified evidence")
    if missing_manifests:
        residuals.append(f"Missing ARTIFACT_MANIFEST.json in {missing_manifests}")
    if index_missing:
        residuals.append(f"EXPORT_INDEX omits {index_missing}")
    if "SST.lean" not in review or "Verification/test_certification.py" not in review:
        residuals.append("REVIEW archive is a metadata-only sidecar (lacks SOURCE tree, tests, and Linux run; fails standalone self-inspection)")
    if acceptance.get("NUMERICAL_VALIDATION") == "PASS" and num_status.get("status") != "PASS":
        residuals.append(f"ACCEPTANCE marks NUMERICAL_VALIDATION=PASS while NUMERICAL_STATUS is {num_status.get('status')}")
    if not (directory / "ISOLATION_FINAL.json").is_file() or "isolation/source.json" not in cert:
        residuals.append("No packaged isolated Python regression receipts (ISOLATION_FINAL.json / isolation/*.json)")
    return {**index, "verification_mode": "historical_research_package_linux_only", "packaging_residuals": residuals}


def check_release(directory):
    if (directory / SUMS).read_bytes() != directory_hashes(directory):
        raise ValueError("Release SHA256SUMS differs from the actual files")
    index = parse((directory / INDEX).read_bytes())
    version = index["release"]
    if index["archives"].keys() != set(KINDS):
        raise ValueError("Incomplete export index")
    if index.get("kind") == "mathematical_research_package":
        if "promoted_from" in index:
            return _check_historical_promoted_research_package(directory, index)
        if index.get("final_certificate") == "LINUX_ONLY_ISSUED":
            return _check_historical_linux_only_research_package(directory, index)
        raise ValueError("Unsupported historical research package schema")
    raw_parts = {}
    for kind in KINDS:
        archive = directory / output_name(version, kind)
        files, manifest, manifest_sha = verify_artifact(archive, kind)
        raw_parts[kind] = archive.read_bytes()
        if index["archives"][kind] != {**file_record(raw_parts[kind]), "file": archive.name,
                                       "members": len(files) + 1, "manifest_sha256": manifest_sha}:
            raise ValueError(f"Export index differs from {archive.name}")
        if kind != "SOURCE" and manifest["release"] != version:
            raise ValueError(f"Archive release mismatch: {kind}")
    source, cert, _, reports = validate_components(raw_parts, version)
    complete, _ = verify_zip(directory / output_name(version, "COMPLETE"))
    review_files, review_manifest, _ = verify_artifact(raw_parts["REVIEW"], "REVIEW", version)
    if verify_review(review_files, review_manifest) != source or any(
            complete[output_name(version, kind)] != raw_parts[kind] for kind in CORE_KINDS):
        raise ValueError("COMPLETE or REVIEW differs from the authoritative source")
    for name in (ACCEPTANCE, METADATA, *DOCS):
        if (directory / name).read_bytes() != complete[name] or (name != METADATA and
                (directory / name).read_bytes() != review_files[name]):
            raise ValueError(f"Distributable metadata differs: {name}")
    receipt = parse((directory / "ISOLATION_FINAL.json").read_bytes())
    if (receipt["review_sha256"] != index["archives"]["REVIEW"]["sha256"] or receipt["status"] != "PASS"
            or receipt["log_sha256"] != sha((directory / "ISOLATION_FINAL.log").read_bytes())
            or receipt["tests"] != parse(cert[ACCEPTANCE])["PYTHON_TESTS"]["review"]):
        raise ValueError("Final REVIEW isolation receipt differs")
    registry = parse(source["THEOREM_REGISTRY.json"])
    expected = index_content(parse(complete[METADATA]), source, cert, reports, registry, index["archives"])
    if index != expected:
        raise ValueError("Export index counts, fingerprints or claims differ from the authoritative components")
    return index


def index_content(identity, source, cert, reports, registry, slots):
    report = next(iter(reports.values()))
    return {"schema_version": 1, **{key: identity[key] for key in
            ("release", "scope", "parent", "git", "mathematical_sha256", "registry_sha256", "dependency_lock_sha256")},
            "source_sha256": fingerprint(source),
            "certificate_sha256": {host: sha(cert[f"runs/{host}/CERTIFICATE.json"]) for host in sorted(reports)},
            "numerical_sha256": slots["NUMERICAL_EVIDENCE"]["sha256"], "archives": slots,
            "declarations": sum(len(t["declarations"]) for t in registry["theorems"]),
            "proof_classification": report["formal_integrity_counts"],
            "open_proof_obligations": sum(len(t.get("unresolved_obligations", [])) for t in registry["theorems"]),
            "certification_status": report["execution_status"], "scientific_status": SCIENCE}


def repo_size(root, included=()):
    totals = {"original_repository_bytes": 0, "generated_build_bytes": 0, "excluded_dependency_bytes": 0}
    large = []
    for directory, folders, filenames in os.walk(root, followlinks=False):
        for name in filenames:
            p = Path(directory) / name
            try:
                size = p.stat(follow_symlinks=False).st_size
            except FileNotFoundError:
                continue
            relative = p.relative_to(root).as_posix()
            totals["original_repository_bytes"] += size
            reason = excluded_reason(relative)
            if "/.lake/packages/" in "/" + relative:
                totals["excluded_dependency_bytes"] += size
            if "/.lake/build/" in "/" + relative:
                totals["generated_build_bytes"] += size
            if relative not in included:
                large.append((size, relative, reason or "outside source allowlist or retained as an independent snapshot"))
    totals["largest_excluded"] = [{"bytes": n, "path": p, "reason": why}
                                  for n, p, why in sorted(large, reverse=True)[:12]]
    return totals


def sizes(slots, source, cert, numeric):
    report = repo_size(ROOT, source)
    report.update({"source_uncompressed_bytes": sum(map(len, source.values())),
                   "certification_uncompressed_bytes": sum(map(len, cert.values())),
                   "numerical_uncompressed_bytes": sum(map(len, numeric.values())),
                   "archive_bytes": {k: v["bytes"] for k, v in slots.items()},
                   "largest_included": [{"path": p, "bytes": n} for n, p in sorted(
                       ((len(raw), name) for bucket in (source, cert, numeric) for name, raw in bucket.items()),
                       reverse=True)[:12]], "truncation": "none"})
    return report


def check_publication_parent(series, receipt, source):
    series_id, slug, _, kind = version_parts(receipt["release"])
    spec_path = f"Integration/ReleaseCandidates/{slug}.json"
    spec = parse(source[spec_path]) if spec_path in source else {}
    baseline = spec.get("publication_baseline")
    pointer_path = series / "CURRENT_RELEASE.json"
    pointer = parse(pointer_path.read_bytes()) if pointer_path.exists() else {}
    if baseline is None and (not pointer or pointer["release"] == receipt["parent"]):
        return
    keys = ("release", "source_sha256", "export_index_sha256")
    if (kind != "mathematical" or not baseline or not pointer or spec["release"] != receipt["release"]
            or spec["parent"] != receipt["parent"]
            or baseline != {key: pointer[key] for key in keys}):
        raise ValueError("Candidate parent is no longer the latest accepted working baseline")
    _, baseline_dir, _, _ = version_parts(baseline["release"])
    _, parent_dir, _, _ = version_parts(receipt["parent"])
    accepted = series / baseline_dir
    accepted_index = check_release(accepted)
    if (accepted_index.get("verification_mode") is not None
            or accepted_index["release"] != baseline["release"]
            or accepted_index["source_sha256"] != baseline["source_sha256"]
            or sha((accepted / INDEX).read_bytes()) != baseline["export_index_sha256"]):
        raise ValueError("Accepted publication baseline differs from its frozen pin")
    parent = check_release(series / parent_dir)
    if (not receipt["parent"].startswith(series_id + "-") or parent["release"] != receipt["parent"]
            or parent["parent"] != baseline["release"]
            or parent["source_sha256"] != spec["parent_source_fingerprint"]
            or parent["archives"]["SOURCE"]["sha256"] != spec["parent_source_sha256"]
            or not {"Windows", "Linux"} <= parent["certificate_sha256"].keys()):
        raise ValueError("Intermediate mathematical parent differs from its frozen pin or lineage")


def publish(candidate, evidence_dirs, series):
    receipt, source_zip, source = read_candidate(candidate)
    release = receipt["release"]
    series.mkdir(parents=True, exist_ok=True)
    lock = series / ".release-publish.lock"
    lock.mkdir()
    try:
        destination = series / version_parts(release)[1]
        if destination.exists():
            raise FileExistsError(f"Release already exists: {destination}")
        pointer = series / "CURRENT_RELEASE.json"
        check_publication_parent(series, receipt, source)
        with TemporaryDirectory(prefix=".release-stage-", dir=series) as temp:
            stage = Path(temp) / "release"
            stage.mkdir()
            index = assemble(stage, receipt, source_zip, source, evidence_dirs, series)
            check_release(stage)
            stage.rename(destination)
        history_path = series / "RELEASE_HISTORY.json"
        history = parse(history_path.read_bytes()) if history_path.is_file() else {"schema_version": 1, "releases": {}}
        history["releases"][release] = {"release": release, "scope": receipt["scope"], "parent": receipt["parent"],
                                        "kind": receipt["kind"], "registered_declarations": index["declarations"],
                                        "certification_status": "PASS", "scientific_status": SCIENCE,
                                        "WORKING_BASELINE_ACCEPTED": True, "RELEASE_QUALIFIED": False,
                                        "export_index_sha256": sha((destination / INDEX).read_bytes())}
        atomic_json(history_path, history)
        atomic_json(pointer, {"schema_version": 1, **history["releases"][release],
                              "mathematical_sha256": index["mathematical_sha256"],
                              "source_sha256": index["source_sha256"],
                              "dependency_lock_sha256": index["dependency_lock_sha256"],
                              "directory": destination.name})
        return destination
    finally:
        lock.rmdir()


def atomic_json(path, model):
    pending = path.with_suffix(".pending")
    with pending.open("xb") as stream:
        stream.write(json_bytes(model))
    pending.replace(path)


def assemble(stage, receipt, source_zip, source, evidence_dirs, series):
    release = receipt["release"]
    scope = receipt["scope"]
    records, reports = read_runs(receipt, source, evidence_dirs)
    report = next(iter(reports.values()))
    platforms = {host: "PASS" if host in reports else "FAIL" if host in records else "NOT_RUN"
                 for host in ("Windows", "Linux", "Darwin")}
    slots = {}
    source_path = stage / output_name(release, "SOURCE")
    source_path.write_bytes(source_zip.read_bytes())
    _, source_manifest, manifest_sha = verify_artifact(source_path, "SOURCE", receipt["source_release"])
    slots["SOURCE"] = {**file_record(source_path.read_bytes()), "file": source_path.name, "members": len(source) + 1,
                       "manifest_sha256": manifest_sha}
    num_path = stage / output_name(release, "NUMERICAL_EVIDENCE")
    slots["NUMERICAL_EVIDENCE"] = build_numerical(num_path, release, source, receipt["source_sha256"], series)
    numerical, numerical_manifest, _ = verify_artifact(num_path)
    binding = {key: receipt[key] for key in ("source_release", "source_archive_sha256", "source_sha256",
                                            "release", "scope", "parent")}
    docs = make_docs(receipt, source)
    cert_assets = {name: row for host in records.values() for name, row in host.items()}
    cert_assets.update(historical_certification(series, release, source))
    cert_assets["CERTIFICATION_BINDING.json"] = member(json_bytes(binding), "certification", release)
    core_review = {name: (raw, {k: row[k] for k in ("role", "required", "origin", "provenance")})
                   for name, raw in source.items() for row in (source_manifest["files"][name],)}
    core_review.update({name: values for name, values in cert_assets.items() if not name.startswith("historical/")})
    core_review.update({n: (v, {k: numerical_manifest["files"][n][k] for k in
                             ("role", "required", "origin", "provenance")})
                        for n, v in numerical.items() if not n.startswith("historical/")})
    core_review.update({name: member(raw, "documentation", release) for name, raw in docs.items()})
    source_isolation, source_log = in_temp(verify_zip(source_path)[0])
    path = stage / output_name(release, "REVIEW")
    with TemporaryDirectory(prefix="sst-review-preview-") as tmp:
        preview = Path(tmp) / path.name
        write_artifact(preview, release, "REVIEW", core_review)
        review_isolation, review_log = in_temp(verify_artifact(preview, "REVIEW", release)[0])
    statuses = {key: "PASS" for key in ("ARCHIVE_INTEGRITY", "SOURCE_INTEGRITY", "ISOLATED_PYTHON_REGRESSIONS",
                "LEAN_BUILD", "KERNEL_REPLAY", "AXIOM_AUDIT", "REGISTRY_AUDIT", "NUMERICAL_VALIDATION")}
    acceptance = {**statuses, "schema_version": 1, "release": release, "scope": scope,
                  "source_sha256": receipt["source_sha256"], "source_archive_sha256": receipt["source_archive_sha256"],
                  "EULERBRIDGE_VERIFICATION": "NOT_RUN", "UPSTREAM_COMPARATOR": "NOT_RUN",
                  "SCIENTIFIC_VALIDATION": "NOT_RUN", "scientific_status": SCIENCE,
                  "RELEASE_QUALIFIED": False, "WORKING_BASELINE_ACCEPTED": True,
                  "PLATFORM_CERTIFICATION": platforms, "gates": report["gates"], "issued_utc": utc_now(),
                  "PYTHON_TESTS": {"source": source_isolation["tests"], "review": review_isolation["tests"]},
                  "offline_reconstruction": "NOT_RUN"}
    if STORY1_LEDGER in source:
        acceptance["RUBAN_STORY_1"] = story1_evidence(source, reports)
    if STORY2_LEDGER in source:
        acceptance["RUBAN_STORY_2"] = story2_evidence(source, reports)
    if story3_ledger_path(source):
        acceptance["RUBAN_STORY_3"] = story3_evidence(source, reports)
    if RC7_STORY5_LEDGER in source:
        acceptance["RC7_STORY_5"] = rc7_story5_evidence(source, reports)
    acceptance_bytes = json_bytes(acceptance)
    cert_assets[ACCEPTANCE] = core_review[ACCEPTANCE] = member(acceptance_bytes, "acceptance", release)
    for label, info, log in (("source", source_isolation, source_log), ("review", review_isolation, review_log)):
        cert_assets[f"isolation/{label}.json"] = member(json_bytes(info), "certification", release)
        cert_assets[f"isolation/{label}.log"] = core_review[f"isolation/{label}.log"] = member(log, "certification", release)
    slots["CERTIFICATION_EVIDENCE"] = write_artifact(stage / output_name(release, "CERTIFICATION_EVIDENCE"),
                                                    release, "CERTIFICATION_EVIDENCE", cert_assets)
    slots["REVIEW"] = write_artifact(path, release, "REVIEW", core_review)
    final, final_log = in_temp(verify_zip(path)[0])
    if final["tests"] != review_isolation["tests"]:
        raise ValueError("Final REVIEW regressions differed from the preview")
    (stage / "ISOLATION_FINAL.json").write_bytes(json_bytes({**final, "review_sha256": slots["REVIEW"]["sha256"]}))
    (stage / "ISOLATION_FINAL.log").write_bytes(final_log)
    identity = parse(source[METADATA])
    bundle_identity = {**identity, "release": release, "parent": receipt["parent"], "scope": scope, "kind": receipt["kind"]}
    for name, raw in {METADATA: json_bytes(bundle_identity), ACCEPTANCE: acceptance_bytes, **docs}.items():
        (stage / name).write_bytes(raw)
    complete = {name: member((stage / name).read_bytes(), "documentation", release)
                for name in (METADATA, ACCEPTANCE, *DOCS)}
    complete.update({slots[kind]["file"]: member((stage / slots[kind]["file"]).read_bytes(), "component", release)
                     for kind in CORE_KINDS})
    slots["COMPLETE"] = write_artifact(stage / output_name(release, "COMPLETE"), release, "COMPLETE", complete)
    cert = {n: raw for n, (raw, _) in cert_assets.items()}
    index = index_content(bundle_identity, source, cert, reports, parse(source["THEOREM_REGISTRY.json"]), slots)
    (stage / INDEX).write_bytes(json_bytes(index))
    (stage / "SIZE_REPORT.json").write_bytes(json_bytes(sizes(slots, source, cert, numerical)))
    (stage / SUMS).write_bytes(directory_hashes(stage))
    return index
