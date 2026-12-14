"""Verify and package the SST-Lean RC4 source, certification and numerical evidence."""

import argparse
from datetime import date
from pathlib import Path
import re
import subprocess
import zipfile

from certification_report import validate_report
from certify import ROOT, local_hashes, normalized
from export_rc3 import (
    check_requirements, documentary_requirements, json_bytes, parse, read, sha, test_log_count,
    verify_members, workbench_snapshot,
)


VERSION = "SST-Lean_v0.3.1-RC4"
POLICY_RELEASE = "v0.3.1-RC4"
RC4_REPORT = "rc4-t012-hopf-final.json"
RC3_REPORT = "rc3-final.json"
PRE_EDIT = "rc4-baseline-pre-edit.json"
RC2_PRE_EDIT = "v0.3.1-rc2-baseline-pre-edit.json"
RC2_REPORT = "v0.3.1-rc2-t001-t053.json"
CI = ".github/workflows/certification.yml"
LOCKS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
REGISTRY = "THEOREM_REGISTRY.json"
CERT_DIR = ROOT / ".lake/certification"
WORKBENCH_PIN = "Integration/WorkbenchReadOnlyBaseline_v0.3.1-rc2.json"
POLICY = "Integration/ReleaseAcceptance_v0.3.1.json"
REMEDIATION = "Integration/FormalIntegrityRemediationLedger.md"
ROUTE_B = "Integration/RouteBProofObligations.md"
HOPF_REVIEW = "Integration/T012_HopfReview_v0.3.1-rc4.md"
RC4_BASELINE = "Integration/RC4BaselinePreEdit.md"
CLAUDE_ARTIFACTS = tuple(f".archive/claude-artifacts-rc4-t012/{name}" for name in (
    "README.md", "GaussDegreeWitness.lean", "HopfCore.lean", "hopf_gauss_map_check.py"))
REVIEW_DOCUMENTS = (
    REMEDIATION, ROUTE_B, HOPF_REVIEW, RC4_BASELINE, "Integration/RC3BaselineInvestigation.md",
    "Integration/T011_T016_ProofReview_v0.3.1-rc3.md", "Integration/T011_T016_NonVacuityReview.md",
    "Verification/IndependentReview.md",
)
REQUIRED_EXTRAS = (*REVIEW_DOCUMENTS, "VALIDATION.md", "ARCHITECTURE.md", *CLAUDE_ARTIFACTS)
BOUND_DOCUMENTS = (POLICY, REMEDIATION, ROUTE_B, WORKBENCH_PIN, REGISTRY, CI, *LOCKS)
ACCEPTANCE = "RC4_ACCEPTANCE.json"
SOURCE_HASHES = "SOURCE_SHA256_LF.json"
REVIEW = "rc4-independent-review.json"
WORKBENCH_BEFORE = "rc4-workbench-before.json"
WORKBENCH_AFTER = "rc4-workbench-after.json"
PYTHON_LOGS = {"windows": "rc4-python-windows.log", "linux": "rc4-python-linux.log"}
HOPF_LOG = "rc4-hopf-python.log"
HOPF_MIN_TESTS = 9
NUMERICAL_REPORTS = ("rc4-unit-circle-quadrature.json", "rc4-ruban-sample.json")
ARCHIVE_KINDS = {"SOURCE", "CERTIFICATION_EVIDENCE", "NUMERICAL_EVIDENCE"}
SCHEMA_VERSION = 3
HOPF_IDS = tuple(f"RC4-H{i:02d}" for i in range(1, 14))
HOPF_STATUSES = {"PROVED", "NOT_PROVED", "UNRESOLVED"}
HOPF_FROZEN_OPEN = {"RC4-H06": "NOT_PROVED", "RC4-H12": "UNRESOLVED", "RC4-H13": "UNRESOLVED"}


def source_entries(certificate):
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    pinned = set(certificate["local_sha256_lf"])
    missing = sorted(set(BOUND_DOCUMENTS) - pinned)
    if missing:
        raise ValueError(f"Certificate did not bind required documents: {missing}")
    required = pinned | set(REQUIRED_EXTRAS)
    allowed_roots = {"SST", "Verification", "scripts", "Integration", ".github"}
    excluded = {"__pycache__", "P1_DiscreteTrefoilCampaign_v0.1.0-outputs", "RouteB_v0.3.1_sources"}
    top_level = {"AGENTS.md", "ARCHITECTURE.md", "AXIOMS.md", "README.md", "ROADMAP.md",
                 "PROVENANCE.md", "VALIDATION.md", "SST.lean", "lean-toolchain",
                 "lakefile.toml", "lake-manifest.json", ".gitignore"}
    for name in tracked:
        path = Path(name)
        if name in top_level or (
            path.parts and path.parts[0] in allowed_roots and not excluded.intersection(path.parts)
            and path.suffix.lower() in {".lean", ".py", ".md", ".json", ".sh", ".cmd", ".yml", ".xyz"}
        ):
            required.add(name)
    entries = {name: (ROOT / name).read_bytes() for name in sorted(required)}
    for name, digest in certificate["local_sha256_lf"].items():
        if sha(normalized(entries[name])) != digest:
            raise ValueError(f"Source differs from Lean certificate: {name}")
    return entries


def source_hashes(entries):
    return {name: sha(normalized(data)) for name, data in sorted(entries.items())}


def archive(out, kind, entries, *, version=VERSION):
    path = out / f"{version}_{kind}.zip"
    manifest = {name: {"sha256": sha(data), "bytes": len(data)} for name, data in sorted(entries.items())}
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as z:
        for name, data in entries.items():
            z.writestr(name, data)
        z.writestr("MANIFEST.json", json_bytes(manifest))
    with zipfile.ZipFile(path) as z:
        verify_members(z, manifest)
    digest = sha(path.read_bytes())
    path.with_suffix(".zip.sha256").write_text(f"{digest}  {path.name}\n", encoding="ascii")
    return {"file": path.name, "sha256": digest, "members": len(manifest) + 1,
            "manifest_sha256": sha(json_bytes(manifest))}


def archive_members(path):
    with zipfile.ZipFile(path) as z:
        return {name: z.read(name) for name in z.namelist() if name != "MANIFEST.json"}


def hopf_evidence(raw):
    records = {}
    for line in raw.decode("utf-8").splitlines():
        if not re.match(r"\| RC4-H\d+ \|", line):
            continue
        key, claim, status, evidence = (x.strip() for x in line.split("|")[1:-1])
        if key in records:
            raise ValueError(f"Duplicate RC4 Hopf evidence row: {key}")
        if status not in HOPF_STATUSES or not evidence:
            raise ValueError(f"Invalid RC4 Hopf evidence status or detail: {key}")
        records[key] = {"claim": claim, "status": status, "evidence": evidence}
    if set(records) != set(HOPF_IDS):
        raise ValueError(f"RC4 Hopf review rows differ: missing={sorted(set(HOPF_IDS) - set(records))}, "
                         f"extra={sorted(set(records) - set(HOPF_IDS))}")
    for key, status in HOPF_FROZEN_OPEN.items():
        if records[key]["status"] != status:
            raise ValueError(f"RC4 Hopf review promotes an open item: {key}")
    return records


def t012_obligations(registry_raw):
    entry = next(t for t in parse(registry_raw)["theorems"] if t["id"] == "SST_T012")
    obligations = entry["unresolved_obligations"]
    if not obligations:
        raise ValueError("SST_T012 must retain its unresolved global degree obligations in RC4")
    return obligations


def snapshot_digest(documents, evidence):
    before = parse(evidence[WORKBENCH_BEFORE])
    after = parse(evidence[WORKBENCH_AFTER])
    pinned = parse(documents[WORKBENCH_PIN])
    if before != after or pinned.keys() != after.keys():
        raise ValueError("Read-only Workbench snapshots disagree")
    count = 0
    for location, baseline in pinned.items():
        expected = baseline["sha256_manifest"]
        snapshot = after[location]
        actual = snapshot["sha256_manifest"]
        if (snapshot["missing"] or snapshot["changed"] or snapshot["expected"] != len(expected)
                or any(actual.get(name) != digest for name, digest in expected.items())):
            raise ValueError(f"Read-only Workbench pin mismatch: {location}")
        count += len(expected)
    if count != 310:
        raise ValueError("Unexpected Workbench baseline coverage")
    return sha(evidence[WORKBENCH_AFTER])


def review_status(evidence, cert, manifest_sha, cert_sha):
    if REVIEW not in evidence:
        return "NOT_RUN"
    review = parse(evidence[REVIEW])
    if (review["schema_version"] != 1 or review["source_manifest_sha256"] != manifest_sha
            or review["certificate_sha256"] != cert_sha):
        raise ValueError("Independent review does not bind this source and certificate")
    if not review["reviewer"].strip() or not review["revision"].strip():
        raise ValueError("Independent review requires a reviewer and revision")
    date.fromisoformat(review["reviewed_on"])
    declarations = {t["id"]: sorted(d["name"] for d in t["declarations"]) for t in cert["theorems"]}
    families = review["families"]
    if families.keys() != declarations.keys():
        raise ValueError("Independent review must cover every certified family")
    for key, verdict in families.items():
        if (sorted(verdict["declarations"]) != declarations[key] or verdict["status"] not in {"PASS", "FAIL"}
                or not verdict["review"].strip()):
            raise ValueError(f"Invalid independent review verdict for {key}")
    return "PASS" if all(v["status"] == "PASS" for v in families.values()) else "FAIL"


def kernel_replay(raw):
    return parse(raw)["checks"]["kernel_replay"]


def acceptance_ledger(cert_raw, source, numerical, documents, evidence, numerical_entries):
    policy_doc = parse(documents[POLICY])
    if policy_doc["release"] != POLICY_RELEASE:
        raise ValueError(f"Qualification policy is not the {POLICY_RELEASE} policy")
    policy = policy_doc["qualification"]
    rules = policy["requirements"]
    cert = parse(cert_raw)
    cert_sha = sha(cert_raw)
    remediation = documentary_requirements(documents[REMEDIATION], r"\| (F\d+|RC2-[^ ]+|T035-GENERAL-HARD-CUTOFF) \|")
    route_b = documentary_requirements(documents[ROUTE_B], r"\| RB-[^ ]+ \|", has_family=True)
    for name, records in (("remediation_ledger", remediation), ("route_b_obligations", route_b)):
        check_requirements(records, {key: rule for key, rule in rules.items() if rule["source"] == name})

    tests = {platform: test_log_count(evidence[name]) for platform, name in PYTHON_LOGS.items()}
    if len(set(tests.values())) != 1:
        raise ValueError("Windows and Linux did not run the same Python test count")
    hopf_tests = test_log_count(numerical_entries[HOPF_LOG])
    if hopf_tests < HOPF_MIN_TESTS:
        raise ValueError("RC4 Hopf numerical log does not cover the registered regressions")
    hopf = hopf_evidence(documents[HOPF_REVIEW])
    obligations = t012_obligations(documents[REGISTRY])
    snapshot_sha = snapshot_digest(documents, evidence)
    review = review_status(evidence, cert, source["manifest_sha256"], cert_sha)
    replay = (f"RC2 pre-edit kernel replay: {kernel_replay(evidence[RC2_PRE_EDIT])}, "
              f"RC2 later replay: {kernel_replay(evidence[RC2_REPORT])}; cause undetermined, "
              f"see RC3BaselineInvestigation.md. RC4 pre-edit kernel replay: {kernel_replay(evidence[PRE_EDIT])}, "
              f"RC3 final replay: {kernel_replay(evidence[RC3_REPORT])}; see RC4BaselinePreEdit.md.")
    supplemental = {
        "P0-HISTORICAL-REPLAY": ("historical_replay", "PARTIAL", replay),
        "P2-PINNED-TOOLS": ("certificate", "PASS", RC4_REPORT),
        "P2-ALL-PYTHON": ("python_logs", "PASS", ", ".join(PYTHON_LOGS.values())),
        "P2-BASELINE-HASHES": ("workbench", "PASS", f"{WORKBENCH_BEFORE}, {WORKBENCH_AFTER}"),
        "P2-CERTIFIED-SOURCE": ("certificate", "PASS", RC4_REPORT),
        "P2-SEPARATE-ARCHIVES": ("archive_verification", "PASS", "EXPORT_INDEX.json and archive manifests"),
        "P2-RELEASE-REVIEW": ("independent_review", review, REVIEW if review != "NOT_RUN" else "G7 independent review pending"),
        "P2-EMPIRICAL": ("empirical", cert["gates"]["G9"]["status"], "Independent empirical validation applies to physical claims"),
    }
    records = remediation | route_b
    for key, (kind, status, detail) in supplemental.items():
        if rules[key]["source"] != kind:
            raise ValueError(f"Unexpected policy evidence source for {key}")
        records[key] = {"requirement": key, "status": status, "evidence": detail}
    check_requirements(records, rules)
    blockers = sorted(key for key, rule in rules.items()
                      if rule["required"] and records[key]["status"] != policy["required_status"])
    policy_flag = policy_doc.get("RELEASE_QUALIFIED") is True
    gates = cert["gates"] | {"G7": cert["gates"]["G7"] | {"status": review}}
    return {
        "schema_version": SCHEMA_VERSION, "release": VERSION, "SOFTWARE_CERTIFICATION_PASS": True,
        "FORMAL_INTEGRITY_INCOMPLETE": bool(blockers),
        "RELEASE_QUALIFIED": not blockers and policy_flag, "policy_release_flag": policy_flag,
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "qualification_policy_sha256_lf": sha(normalized(documents[POLICY])),
        "certificate_sha256": cert_sha,
        "workbench_before_after_sha256": snapshot_sha, "tests": tests, "hopf_numerical_tests": hopf_tests,
        "archive_content_digests": {"SOURCE": source["sha256"], "NUMERICAL_EVIDENCE": numerical["sha256"]},
        "gates": gates, "blockers": blockers, "requirements": records,
        "t012_hopf_evidence": hopf, "t012_unresolved_obligations": obligations,
    }


def verify_export(out, trusted_policy=None):
    index = read(out / "EXPORT_INDEX.json")
    if index["schema_version"] != SCHEMA_VERSION or index["release"] != VERSION:
        raise ValueError("Invalid export index version")
    if set(index["archives"]) != ARCHIVE_KINDS:
        raise ValueError("Export does not contain the three required archives")
    for kind, record in index["archives"].items():
        if record["file"] != f"{VERSION}_{kind}.zip":
            raise ValueError(f"Unexpected archive filename for {kind}")
        path = out / record["file"]
        sidecar = path.with_suffix(".zip.sha256").read_text(encoding="ascii").strip()
        if sha(path.read_bytes()) != record["sha256"] or sidecar != f"{record['sha256']}  {path.name}":
            raise ValueError(f"Archive hash mismatch: {path.name}")
        with zipfile.ZipFile(path) as z:
            raw = z.read("MANIFEST.json")
            if sha(raw) != record["manifest_sha256"] or len(z.namelist()) != record["members"]:
                raise ValueError(f"Export index manifest mismatch: {path.name}")
            verify_members(z, parse(raw))
    archives = index["archives"]
    evidence = archive_members(out / archives["CERTIFICATION_EVIDENCE"]["file"])
    numerical = archive_members(out / archives["NUMERICAL_EVIDENCE"]["file"])
    source = archive_members(out / archives["SOURCE"]["file"])
    ledger_raw = evidence[ACCEPTANCE]
    if (out / ACCEPTANCE).read_bytes() != ledger_raw:
        raise ValueError("Loose acceptance ledger differs from embedded ledger")
    if index["acceptance_sha256"] != sha(ledger_raw):
        raise ValueError("Export index acceptance digest mismatch")
    cert_raw = evidence[RC4_REPORT]
    cert = parse(cert_raw)
    validate_report(cert)
    acceptance = parse(ledger_raw)
    if (cert["execution_status"] != "PASS" or acceptance["certificate_sha256"] != sha(cert_raw)
            or acceptance["release"] != VERSION or acceptance["schema_version"] != SCHEMA_VERSION):
        raise ValueError("Invalid candidate acceptance or certificate binding")
    if acceptance["archive_content_digests"] != {
            kind: archives[kind]["sha256"] for kind in ("SOURCE", "NUMERICAL_EVIDENCE")}:
        raise ValueError("Acceptance ledger does not bind source and numerical archives")

    pins = cert["local_sha256_lf"]
    missing = sorted(set(BOUND_DOCUMENTS) - pins.keys())
    if missing:
        raise ValueError(f"Certificate does not bind required documents: {missing}")
    for name, digest in pins.items():
        if name not in source or sha(normalized(source[name])) != digest:
            raise ValueError(f"Archive source differs from certified input: {name}")
    if parse(evidence[SOURCE_HASHES]) != source_hashes(source):
        raise ValueError("Source hash record differs from the SOURCE archive")
    missing = sorted(set(REQUIRED_EXTRAS) - source.keys())
    if missing:
        raise ValueError(f"SOURCE archive lacks required RC4 documents: {missing}")
    for name in REVIEW_DOCUMENTS:
        if evidence[name] != source[name]:
            raise ValueError(f"Certification copy differs from source: {name}")

    policy_raw = (ROOT / POLICY).read_bytes() if trusted_policy is None else trusted_policy
    if normalized(source[POLICY]) != normalized(policy_raw):
        raise ValueError("Archived qualification policy differs from the trusted policy")
    expected = acceptance_ledger(cert_raw, archives["SOURCE"], archives["NUMERICAL_EVIDENCE"],
                                 source, evidence, numerical)
    qualified = expected["RELEASE_QUALIFIED"]
    if any(value is not qualified for value in (index["RELEASE_QUALIFIED"], acceptance["RELEASE_QUALIFIED"])):
        raise ValueError("Release flags do not match the verified qualification decision")
    if acceptance != expected:
        raise ValueError("Acceptance ledger does not match the verified evidence")
    return index


def record_workbench_before(path=CERT_DIR / WORKBENCH_BEFORE, snapshot=workbench_snapshot):
    with open(path, "xb") as handle:
        handle.write(json_bytes(snapshot()))
    return path


def export(out):
    cert_raw = (CERT_DIR / RC4_REPORT).read_bytes()
    cert = parse(cert_raw)
    if cert["execution_status"] != "PASS" or cert["local_sha256_lf"] != local_hashes():
        raise ValueError("A passing RC4 certificate bound to the current source is required")
    validate_report(cert)
    documents = source_entries(cert)
    evidence_names = (PRE_EDIT, RC3_REPORT, RC2_PRE_EDIT, RC2_REPORT, *PYTHON_LOGS.values(), WORKBENCH_BEFORE)
    evidence = {name: (CERT_DIR / name).read_bytes() for name in evidence_names}
    evidence[RC4_REPORT] = cert_raw
    evidence[WORKBENCH_AFTER] = json_bytes(workbench_snapshot())
    if (CERT_DIR / REVIEW).is_file():
        evidence[REVIEW] = (CERT_DIR / REVIEW).read_bytes()
    if any(read(CERT_DIR / name)["status"] != "PASS" for name in NUMERICAL_REPORTS):
        raise ValueError("RC4 numerical evidence is incomplete")
    numerical = {name: (CERT_DIR / name).read_bytes() for name in (*NUMERICAL_REPORTS, HOPF_LOG)}
    seed = read(ROOT / "Integration/RubanT023GeometryCertificate.json")["seed"]["path_bundled"]
    numerical[seed] = (ROOT / seed).read_bytes()
    for name in ("Integration/RubanT023GeometryCertificate.json",
                 "Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/summary.json"):
        numerical[name] = (ROOT / name).read_bytes()
    out.mkdir(parents=True, exist_ok=False)
    source = archive(out, "SOURCE", documents)
    numeric = archive(out, "NUMERICAL_EVIDENCE", numerical)
    acceptance = acceptance_ledger(cert_raw, source, numeric, documents, evidence, numerical)
    for name in REVIEW_DOCUMENTS:
        evidence[name] = documents[name]
    evidence[SOURCE_HASHES] = json_bytes(source_hashes(documents))
    evidence[ACCEPTANCE] = json_bytes(acceptance)
    certification = archive(out, "CERTIFICATION_EVIDENCE", evidence)
    (out / ACCEPTANCE).write_bytes(evidence[ACCEPTANCE])
    (out / "EXPORT_INDEX.json").write_bytes(json_bytes({
        "schema_version": SCHEMA_VERSION, "release": VERSION,
        "RELEASE_QUALIFIED": acceptance["RELEASE_QUALIFIED"], "acceptance_sha256": sha(evidence[ACCEPTANCE]),
        "archives": {"SOURCE": source, "CERTIFICATION_EVIDENCE": certification, "NUMERICAL_EVIDENCE": numeric},
    }))
    verify_export(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path)
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--record-workbench-before", action="store_true",
                        help=f"write .lake/certification/{WORKBENCH_BEFORE} once, before RC4 certification")
    args = parser.parse_args()
    try:
        if args.record_workbench_before:
            print(f"Recorded {record_workbench_before()}")
            return
        if args.out_dir is None:
            parser.error("--out-dir is required")
        if args.verify_only:
            verify_export(args.out_dir)
        else:
            export(args.out_dir)
    except (OSError, KeyError, TypeError, ValueError, StopIteration, zipfile.BadZipFile) as error:
        parser.exit(1, f"RC4 export failed: {error}\n")
    print(f"PASS: RC4 archives and export index verified at {args.out_dir}")


if __name__ == "__main__":
    main()
