"""Export and verify the RC5 Hopf integral proof and its supporting evidence."""

import argparse
from pathlib import Path
import zipfile

from certification_report import TRUSTED_AXIOMS, validate_report
from certify import ROOT, local_hashes, normalized
from export_rc3 import json_bytes, parse, read, sha, verify_members, workbench_snapshot
from export_rc4 import source_entries, source_hashes


VERSION = "SST-Lean_v0.3.1-RC5"
REPORT = "rc5-t012-hopf-integral-final.json"
BASELINE = "rc5-t012-rc4-fresh-baseline.json"
REVIEW = "Integration/T012_HopfIntegralReview_v0.3.1-rc5.md"
POLICY = "Integration/ReleaseAcceptance_v0.3.1-RC5.json"
CERT_DIR = ROOT / ".lake/certification"
HOPF = "SST.ThinTube.Hopf."
ENDPOINTS = ("hopfShift_linking_eq_neg_one", "hopf_linking_eq_neg_one")
CATEGORIES = ("SOURCE", "CERTIFICATION_EVIDENCE", "NUMERICAL_EVIDENCE")
NUMERICAL = "rc5-hopf-integral-numerical.json"
WINDOWS_TESTS = "rc5-python-windows.log"


def verify_certificate(certificate):
    validate_report(certificate)
    if certificate["execution_status"] != "PASS" or "SST.Vorticity.HopfIntegral" not in certificate["kernel_modules"]:
        raise ValueError("The Hopf integral module needs a passing kernel replay")
    t012 = next(t for t in certificate["theorems"] if t["id"] == "SST_T012")
    proofs = {d["name"]: d for d in t012["declarations"]}
    for theorem in ENDPOINTS:
        proof = proofs[HOPF + theorem]
        if not isinstance(proof["axioms"], list) or not set(proof["axioms"]) <= TRUSTED_AXIOMS:
            raise ValueError(f"Unverified axiom dependencies for {theorem}")
    return {HOPF + theorem: proofs[HOPF + theorem]["axioms"] for theorem in ENDPOINTS}


def archive(out, kind, entries):
    path = out / f"{VERSION}_{kind}.zip"
    manifest = json_bytes({name: {"sha256": sha(data), "bytes": len(data)} for name, data in entries.items()})
    with zipfile.ZipFile(path, "w") as bundle:
        for name, data in sorted((entries | {"MANIFEST.json": manifest}).items()):
            bundle.writestr(zipfile.ZipInfo(name), data, compress_type=zipfile.ZIP_DEFLATED)
    digest = sha(path.read_bytes())
    path.with_suffix(".zip.sha256").write_text(f"{digest}  {path.name}\n", encoding="ascii")
    return {"file": path.name, "sha256": digest, "manifest_sha256": sha(manifest), "members": len(entries) + 1}


def verify_export(out):
    index = read(out / "EXPORT_INDEX.json")
    if (index["release"] != VERSION or index["RELEASE_QUALIFIED"] is not False
            or set(index["archives"]) != set(CATEGORIES)):
        raise ValueError("Unexpected RC5 export index")
    entries = {}
    for kind in CATEGORIES:
        record = index["archives"][kind]
        path = out / f"{VERSION}_{kind}.zip"
        actual = sha(path.read_bytes())
        sidecar = path.with_suffix(".zip.sha256").read_text(encoding="ascii").strip()
        if record["file"] != path.name or record["sha256"] != actual or sidecar != f"{actual}  {path.name}":
            raise ValueError(f"RC5 archive digest mismatch: {kind}")
        with zipfile.ZipFile(path) as bundle:
            manifest = bundle.read("MANIFEST.json")
            if sha(manifest) != record["manifest_sha256"] or len(bundle.namelist()) != record["members"]:
                raise ValueError(f"RC5 manifest mismatch: {kind}")
            members = parse(manifest)
            verify_members(bundle, members)
            entries[kind] = {name: bundle.read(name) for name in members}
    cert_raw = entries["CERTIFICATION_EVIDENCE"][REPORT]
    certificate = parse(cert_raw)
    endpoint_axioms = verify_certificate(certificate)
    source = entries["SOURCE"]
    frozen = parse(entries["CERTIFICATION_EVIDENCE"]["SOURCE_SHA256_LF.json"])
    if source_hashes(source) != frozen or certificate["local_sha256_lf"] != {
            name: sha(normalized(source[name])) for name in certificate["local_sha256_lf"]}:
        raise ValueError("RC5 source is not bound to the certificate")
    if (index["certificate_sha256"] != sha(cert_raw) or index["endpoint_axioms"] != endpoint_axioms
            or parse(source[POLICY])["RELEASE_QUALIFIED"] is not False):
        raise ValueError("RC5 certification and acceptance metadata disagree")


def export(out):
    cert_raw = (CERT_DIR / REPORT).read_bytes()
    certificate = parse(cert_raw)
    endpoint_axioms = verify_certificate(certificate)
    if certificate["local_sha256_lf"] != local_hashes():
        raise ValueError("Run RC5 certification against the exact source to export")
    source = source_entries(certificate)
    source[REVIEW] = (ROOT / REVIEW).read_bytes()
    rc4_snapshot = read(CERT_DIR / "rc4-workbench-before.json")
    current_snapshot = workbench_snapshot()
    if current_snapshot != rc4_snapshot:
        raise ValueError("Workbench trees differ from the frozen RC4 inventory")
    evidence = {name: (CERT_DIR / name).read_bytes() for name in (
        REPORT, BASELINE, WINDOWS_TESTS, "rc4-t012-hopf-final.json", "rc5-hopf-endpoint-axioms.txt")}
    evidence[REVIEW] = source[REVIEW]
    evidence["SOURCE_SHA256_LF.json"] = json_bytes(source_hashes(source))
    evidence["rc5-workbench-snapshot.json"] = json_bytes(current_snapshot)
    numerical = {NUMERICAL: (CERT_DIR / NUMERICAL).read_bytes()}
    out.mkdir(parents=True, exist_ok=False)
    records = {kind: archive(out, kind, members)
               for kind, members in zip(CATEGORIES, (source, evidence, numerical), strict=True)}
    (out / "EXPORT_INDEX.json").write_bytes(json_bytes({
        "release": VERSION, "schema_version": 1, "RELEASE_QUALIFIED": False,
        "certificate_sha256": sha(cert_raw), "endpoint_axioms": endpoint_axioms, "archives": records,
    }))
    verify_export(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    try:
        (verify_export if args.verify_only else export)(args.out_dir)
    except (OSError, KeyError, ValueError, StopIteration, zipfile.BadZipFile) as error:
        parser.exit(1, f"RC5 export failed: {error}\n")
    print(f"PASS: RC5 archives verified at {args.out_dir}")


if __name__ == "__main__":
    main()
