"""Verify and package the SST-Lean RC3 source, certification and numerical evidence."""

import argparse
from datetime import date
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile

from certification_report import validate_report
from certify import ROOT, local_hashes, normalized, unique_object


VERSION = "SST-Lean_v0.3.1-RC3"
RC3_REPORT = "rc3-final.json"
CI = ".github/workflows/certification.yml"
CERT_DIR = ROOT / ".lake/certification"
WORKBENCH_PIN = "Integration/WorkbenchReadOnlyBaseline_v0.3.1-rc2.json"
POLICY = "Integration/ReleaseAcceptance_v0.3.1.json"
REMEDIATION = "Integration/FormalIntegrityRemediationLedger.md"
ROUTE_B = "Integration/RouteBProofObligations.md"
ACCEPTANCE = "RC3_ACCEPTANCE.json"
REVIEW = "rc3-independent-review.json"
PRE_EDIT = "v0.3.1-rc2-baseline-pre-edit.json"
RC2_REPORT = "v0.3.1-rc2-t001-t053.json"
WORKBENCH_BEFORE = "rc3-workbench-before.json"
WORKBENCH_AFTER = "rc3-workbench-after.json"
PYTHON_LOGS = {"windows": "rc3-python-windows.log", "linux": "rc3-python-linux.log"}
ARCHIVE_KINDS = {"SOURCE", "CERTIFICATION_EVIDENCE", "NUMERICAL_EVIDENCE"}
SCHEMA_VERSION = 2
LEGACY_CERTIFICATE_SHA256 = "7b6140bf7cc5a2314536c68fa41a8efe1569384ac6b3e25c98d64b5310822333"
LEGACY_ACCEPTANCE_SHA256 = "bd7ffa44fa87f0945e44ddd6df8677216f169da6379b3760da674250a60f9d1b"
STATUSES = {"PASS", "PARTIAL", "UNRESOLVED", "NOT_RUN", "FAIL"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def parse(data):
    return json.loads(data, object_pairs_hook=unique_object)


def read(path):
    return parse(path.read_bytes())


def workbench_snapshot():
    result = {}
    for location, baseline in read(ROOT / WORKBENCH_PIN).items():
        base = Path(location)
        if not base.is_dir():
            raise ValueError(f"Workbench package is missing: {base}")
        files = {str(f.relative_to(base)): sha(f.read_bytes()) for f in base.rglob("*") if f.is_file()}
        expected = baseline["sha256_manifest"]
        missing = sorted(expected.keys() - files.keys())
        changed = sorted(name for name in expected.keys() & files.keys() if expected[name] != files[name])
        extra = sorted(files.keys() - expected.keys())
        result[location] = {"actual": len(files), "expected": len(expected), "missing": missing,
                            "changed": changed, "extra": extra, "sha256_manifest": files}
    return result


def source_entries(certificate):
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    pinned = set(certificate["local_sha256_lf"])
    if CI not in pinned:
        raise ValueError("Certificate did not bind the CI workflow")
    required = pinned | {"Integration/RC3BaselineInvestigation.md",
                         "Integration/T011_T016_ProofReview_v0.3.1-rc3.md",
                         "Integration/FormalIntegrityRemediationLedger.md",
                         "Integration/RouteBProofObligations.md", "VALIDATION.md", "ARCHITECTURE.md"}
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


def archive(out, kind, entries):
    path = out / f"{VERSION}_{kind}.zip"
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


def verify_members(z, manifest):
    filenames = z.namelist()
    if len(filenames) != len(set(filenames)) or set(filenames) != manifest.keys() | {"MANIFEST.json"}:
        raise ValueError("Archive file set or uniqueness differs from its manifest")
    for name, record in manifest.items():
        data = z.read(name)
        if record != {"sha256": sha(data), "bytes": len(data)}:
            raise ValueError(f"Archive member does not match manifest: {name}")


def check_requirements(records, expected):
    missing = sorted(expected.keys() - records.keys())
    extra = sorted(records.keys() - expected.keys())
    if missing or extra:
        raise ValueError(f"Requirement IDs differ from policy: missing={missing}, extra={extra}")
    for key, record in records.items():
        if record["status"] not in STATUSES or not record["evidence"].strip():
            raise ValueError(f"Invalid requirement status or evidence: {key}")


def verify_export(out):
    index = read(out / "EXPORT_INDEX.json")
    schema = index["schema_version"]
    if type(schema) is not int or schema not in {1, SCHEMA_VERSION} or index["release"] != VERSION:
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
    with zipfile.ZipFile(out / archives["CERTIFICATION_EVIDENCE"]["file"]) as z:
        evidence = {name: z.read(name) for name in z.namelist() if name != "MANIFEST.json"}
    ledger_raw = evidence[ACCEPTANCE]
    if (out / ACCEPTANCE).read_bytes() != ledger_raw:
        raise ValueError("Loose acceptance ledger differs from embedded ledger")
    if schema == SCHEMA_VERSION and index["acceptance_sha256"] != sha(ledger_raw):
        raise ValueError("Export index acceptance digest mismatch")
    cert_raw = evidence[RC3_REPORT]
    cert = parse(cert_raw)
    validate_report(cert)
    acceptance = parse(ledger_raw)
    if (cert["execution_status"] != "PASS" or acceptance["certificate_sha256"] != sha(cert_raw)
            or acceptance["release"] != VERSION or acceptance["schema_version"] != schema):
        raise ValueError("Invalid candidate acceptance or certificate binding")
    if acceptance["archive_content_digests"] != {
            kind: archives[kind]["sha256"] for kind in ("SOURCE", "NUMERICAL_EVIDENCE")}:
        raise ValueError("Acceptance ledger does not bind source and numerical archives")

    policy_raw = (ROOT / POLICY).read_bytes()
    policy = parse(policy_raw)["qualification"]
    check_requirements(acceptance["requirements"], policy["requirements"])
    source_hashes = cert["local_sha256_lf"]
    with zipfile.ZipFile(out / archives["SOURCE"]["file"]) as z:
        if CI not in source_hashes:
            raise ValueError("CI workflow missing from the source binding")
        for name, digest in source_hashes.items():
            if sha(normalized(z.read(name))) != digest:
                raise ValueError(f"Archive source differs from certified input: {name}")
        if schema == SCHEMA_VERSION:
            documents = {name: z.read(name) for name in (POLICY, REMEDIATION, ROUTE_B, WORKBENCH_PIN)}

    if schema == 1:
        if sha(cert_raw) != LEGACY_CERTIFICATE_SHA256:
            raise ValueError("Only the frozen RC3 certificate is supported with export schema 1")
        if (index["RELEASE_QUALIFIED"] is not False or acceptance["RELEASE_QUALIFIED"] is not False
                or acceptance["FORMAL_INTEGRITY_INCOMPLETE"] is not True):
            raise ValueError("Release flags do not match the frozen RC3 decision")
        if sha(ledger_raw) != LEGACY_ACCEPTANCE_SHA256:
            raise ValueError("Acceptance ledger differs from the frozen RC3 ledger")
        return index

    if not documents.keys() <= source_hashes.keys():
        raise ValueError("Certificate does not bind the qualification policy and its source documents")
    if normalized(documents[POLICY]) != normalized(policy_raw):
        raise ValueError("Archived qualification policy differs from the trusted policy")
    expected = acceptance_ledger(cert_raw, archives["SOURCE"], archives["NUMERICAL_EVIDENCE"], documents, evidence)
    qualified = expected["RELEASE_QUALIFIED"]
    if any(value is not qualified for value in (index["RELEASE_QUALIFIED"], acceptance["RELEASE_QUALIFIED"])):
        raise ValueError("Release flags do not match the verified qualification decision")
    if (acceptance["FORMAL_INTEGRITY_INCOMPLETE"] is not expected["FORMAL_INTEGRITY_INCOMPLETE"]
            or acceptance["SOFTWARE_CERTIFICATION_PASS"] is not True or acceptance != expected):
        raise ValueError("Acceptance ledger does not match the verified evidence")
    return index


def test_log_count(data):
    text = data.decode("utf-8-sig")
    match = re.search(r"Ran (\d+) tests?", text)
    if not match or not re.search(r"^OK[ \t\r]*$", text, re.MULTILINE) or int(match[1]) == 0:
        raise ValueError("Python test log does not record a passing run")
    return int(match[1])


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


def documentary_requirements(raw, pattern, has_family=False):
    records = {}
    for line in raw.decode("utf-8").splitlines():
        if not re.match(pattern, line):
            continue
        key, requirement, *fields = (x.strip() for x in line.split("|")[1:-1])
        if key in records:
            raise ValueError(f"Duplicate cumulative requirement: {key}")
        status, evidence = fields[1:] if has_family else fields
        records[key] = {"requirement": requirement, "status": status, "evidence": evidence}
        if has_family:
            records[key]["family"] = fields[0]
    return records


def acceptance_ledger(cert_raw, source, numerical, documents, evidence):
    policy = parse(documents[POLICY])["qualification"]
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
    snapshot_sha = snapshot_digest(documents, evidence)
    review = review_status(evidence, cert, source["manifest_sha256"], cert_sha)
    historical = parse(evidence[PRE_EDIT])["checks"]["kernel_replay"]
    later = parse(evidence[RC2_REPORT])["checks"]["kernel_replay"]
    supplemental = {
        "P0-HISTORICAL-REPLAY": ("historical_replay", "PARTIAL", f"RC2 pre-edit kernel replay: {historical}, later replay: {later}. See RC3BaselineInvestigation.md."),
        "P2-PINNED-TOOLS": ("certificate", "PASS", RC3_REPORT),
        "P2-ALL-PYTHON": ("python_logs", "PASS", ", ".join(PYTHON_LOGS.values())),
        "P2-BASELINE-HASHES": ("workbench", "PASS", f"{WORKBENCH_BEFORE}, {WORKBENCH_AFTER}"),
        "P2-CERTIFIED-SOURCE": ("certificate", "PASS", RC3_REPORT),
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
    gates = cert["gates"] | {"G7": cert["gates"]["G7"] | {"status": review}}
    return {
        "schema_version": SCHEMA_VERSION, "release": VERSION, "SOFTWARE_CERTIFICATION_PASS": True,
        "FORMAL_INTEGRITY_INCOMPLETE": bool(blockers), "RELEASE_QUALIFIED": not blockers,
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "qualification_policy_sha256_lf": sha(normalized(documents[POLICY])),
        "certificate_sha256": cert_sha,
        "workbench_before_after_sha256": snapshot_sha, "tests": tests,
        "archive_content_digests": {"SOURCE": source["sha256"], "NUMERICAL_EVIDENCE": numerical["sha256"]},
        "gates": gates, "blockers": blockers, "requirements": records,
    }


def export(out):
    cert_raw = (CERT_DIR / RC3_REPORT).read_bytes()
    cert = parse(cert_raw)
    if cert["execution_status"] != "PASS" or cert["local_sha256_lf"] != local_hashes():
        raise ValueError("A passing RC3 certificate bound to the current source is required")
    validate_report(cert)
    documents = source_entries(cert)
    evidence_names = (PRE_EDIT, RC2_REPORT, *PYTHON_LOGS.values(), WORKBENCH_BEFORE)
    evidence = {name: (CERT_DIR / name).read_bytes() for name in evidence_names}
    evidence[RC3_REPORT] = cert_raw
    evidence[WORKBENCH_AFTER] = json_bytes(workbench_snapshot())
    if (CERT_DIR / REVIEW).is_file():
        evidence[REVIEW] = (CERT_DIR / REVIEW).read_bytes()
    numerical_reports = ("rc3-unit-circle-quadrature.json", "rc3-ruban-sample.json")
    if any(read(CERT_DIR / name)["status"] != "PASS" for name in numerical_reports):
        raise ValueError("RC3 numerical evidence is incomplete")
    out.mkdir(parents=True, exist_ok=False)
    source = archive(out, "SOURCE", documents)
    numerical = {name: (CERT_DIR / name).read_bytes() for name in numerical_reports}
    seed = read(ROOT / "Integration/RubanT023GeometryCertificate.json")["seed"]["path_bundled"]
    numerical[seed] = (ROOT / seed).read_bytes()
    for name in ("Integration/RubanT023GeometryCertificate.json",
                 "Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/summary.json"):
        numerical[name] = (ROOT / name).read_bytes()
    numeric = archive(out, "NUMERICAL_EVIDENCE", numerical)
    acceptance = acceptance_ledger(cert_raw, source, numeric, documents, evidence)
    for name in (REMEDIATION, "Integration/RC3BaselineInvestigation.md",
                 "Integration/T011_T016_ProofReview_v0.3.1-rc3.md", ROUTE_B,
                 "Verification/IndependentReview.md"):
        evidence[name] = documents[name]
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
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    try:
        if args.verify_only:
            verify_export(args.out_dir)
        else:
            export(args.out_dir)
    except (OSError, KeyError, TypeError, ValueError, zipfile.BadZipFile) as error:
        parser.exit(1, f"RC3 export failed: {error}\n")
    print(f"PASS: RC3 archives and export index verified at {args.out_dir}")


if __name__ == "__main__":
    main()
