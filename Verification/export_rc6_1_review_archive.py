"""Export and verify the source-bound RC6.1 independent review archive."""

import argparse
from pathlib import Path, PurePosixPath
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, BadZipFile, ZipFile

from certification_report import validate_report
from certify import ROOT, local_hashes, normalized
from export_rc3 import json_bytes, parse, sha, test_log_count
from export_rc4 import CLAUDE_ARTIFACTS, source_entries
from export_rc6 import AUDIT, AUDIT_FILES


DEFAULT_OUT = ROOT / ".archive/v0.3.1-RC6.1-t001-t053-remediation.zip"
DEFAULT_REPORT = ROOT / ".lake/certification/rc6-1-review.json"
PREFIX = "SST-Lean_v0.3.1-RC6.1-t001-t053"
MANIFEST = "REVIEW_MANIFEST.json"
CERTIFICATE = ".lake/certification/rc6-1-review.json"
EXACT_RUBAN = "SST.FiniteCore.rubanReferenceRibbon_selfLinking_eq_neg_six"
HISTORICAL_FIXTURES = dict(zip(CLAUDE_ARTIFACTS, (
    "1d5cc5663260b3ec92b4c18e6719fe1aa86fdced2b905de552fc38ffbfc3deaa",
    "cd8f08edc8a900a6c5762ad36181c6ded5c142aeba940a9886de99017f76e56a",
    "37d546737733a20e477a64f287f676dc0e547f59646bd51685ed07f7312df9e6",
    "b6cc634475b5914eb617d687e97422229baa261ed454a56e34c2161bdf7e9a71",
), strict=True))
BRIDGE_FILES = (
    "README.md", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "SSTEulerBridge.lean",
    "SSTEulerBridge/CauchyTransport.lean", "Verification/AxiomAudit.lean",
)
REVIEW_DOCUMENTS = (
    *(AUDIT + name for name in AUDIT_FILES), *("EulerBridge/" + name for name in BRIDGE_FILES),
    "Integration/FormalIntegrityClassification_v0.3.1-rc6.md",
    "Integration/T012_SubObligations_v0.3.1-rc6.md",
    "Integration/T012_HopfIntegralReview_v0.3.1-rc5.md",
    "Integration/RC6_1_RubanReview.md",
)


def check_fixtures(entries):
    history = {p: sha(normalized(raw)) for p, raw in entries.items() if p.startswith(".archive/")}
    if history != HISTORICAL_FIXTURES:
        raise ValueError("The review requires exactly the frozen RC4 Claude regression fixtures")


def check_certificate(report, entries):
    validate_report(report)
    if (report["mode"]["offline"] or report["execution_status"] != "PASS"
            or report["checks"]["kernel_replay"] != "PASS"):
        raise ValueError("A passing online kernel certificate is required for RC6.1")
    for name, digest in report["local_sha256_lf"].items():
        if name not in entries or sha(normalized(entries[name])) != digest:
            raise ValueError(f"Review source does not match the certificate: {name}")


def file_records(entries):
    return {name: {"sha256": sha(content), "bytes": len(content)} for name, content in entries.items()}


def read_bundle(path):
    with ZipFile(path) as bundle:
        names = bundle.namelist()
        if len(names) != len(set(names)) or any(not name.startswith(PREFIX + "/") for name in names):
            raise ValueError("Duplicate review members or invalid archive root")
        entries = {name.removeprefix(PREFIX + "/"): bundle.read(name) for name in names}
    for name in entries:
        p = PurePosixPath(name)
        if (p.as_posix() != name or p.is_absolute() or ".." in p.parts or ":" in name or "\\" in name
                or any(part in {"__pycache__", ".git", ".venv"} for part in p.parts)
                or (name.startswith(".lake/") and name != CERTIFICATE)):
            raise ValueError(f"Unexpected review archive path: {name}")
    manifest = entries.pop(MANIFEST)
    if parse(manifest) != {"schema_version": 1, "files": file_records(entries)}:
        raise ValueError("Review archive manifest does not match its members")
    check_fixtures(entries)
    check_certificate(parse(entries[CERTIFICATE]), entries)
    return entries, manifest


def sidecars(path):
    return (path.with_suffix(".zip.sha256"), path.with_suffix(".acceptance.json"),
            path.with_suffix(".archive-python.log"))


def acceptance(path, entries, manifest, log):
    report = parse(entries[CERTIFICATE])
    exact_ruban_checked = any(
        row["id"] == "SST_T036" and row.get("kernel_checked") == "KERNEL_CHECKED"
        and any(decl["name"] == EXACT_RUBAN and isinstance(decl["axioms"], list)
                for decl in row["declarations"])
        for row in report["theorems"]
    )
    return {
        "schema_version": 1, "release": "v0.3.1-RC6.1", "RELEASE_QUALIFIED": False,
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED", "archive_sha256": sha(path.read_bytes()),
        "manifest_sha256": sha(manifest), "certificate_sha256": sha(entries[CERTIFICATE]),
        "certified_source_inventory_sha256": sha(json_bytes(report["local_sha256_lf"])),
        "gates": report["gates"], "isolated_archive_python": {
            "status": "PASS", "tests": test_log_count(log), "log_sha256": sha(log),
        },
        "requirements": {
            "P0-historical-fixtures": "PASS",
            "P0-isolated-archive-regressions": "PASS",
            "P1-exact-native-self-linking": "KERNEL_CHECKED" if exact_ruban_checked else "UNRESOLVED",
            "P2-tubular-chart-and-reach": "UNRESOLVED",
        },
    }


def verify(path):
    entries, manifest = read_bundle(path)
    sha_path, ledger_path, log_path = sidecars(path)
    expected = acceptance(path, entries, manifest, log_path.read_bytes())
    if parse(ledger_path.read_bytes()) != expected:
        raise ValueError("RC6.1 acceptance record disagrees with source and verification evidence")
    if sha_path.read_text(encoding="ascii").strip() != f"{expected['archive_sha256']}  {path.name}":
        raise ValueError("RC6.1 archive SHA-256 sidecar mismatch")


def export(path, report_path):
    if any(p.exists() for p in (path, *sidecars(path))):
        raise FileExistsError("Choose a new RC6.1 review output path")
    report_bytes = report_path.read_bytes()
    report = parse(report_bytes)
    if report["local_sha256_lf"] != local_hashes():
        raise ValueError("Run complete RC6.1 certification against the exact working source")
    source = source_entries(report)
    source.update({name: (ROOT / name).read_bytes() for name in REVIEW_DOCUMENTS})
    entries = {name: normalized(data) for name, data in source.items()}
    entries[CERTIFICATE] = report_bytes
    check_fixtures(entries)
    check_certificate(report, entries)
    manifest = json_bytes({"schema_version": 1, "files": file_records(entries)})

    path.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=path.parent) as temp:
        stage = Path(temp)
        staged_zip = stage / path.name
        with ZipFile(staged_zip, "w", compression=ZIP_DEFLATED) as bundle:
            for name, content in sorted((entries | {MANIFEST: manifest}).items()):
                bundle.writestr(f"{PREFIX}/{name}", content)
        read_bundle(staged_zip)
        with ZipFile(staged_zip) as bundle:
            bundle.extractall(stage / "clean")
        isolated = stage / "clean" / PREFIX
        probe = subprocess.run(
            [sys.executable, "-E", "-B", "-m", "unittest", "discover", "-s", "Verification", "-p", "test_*.py"],
            cwd=isolated, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
        )
        if probe.returncode:
            raise ValueError(probe.stdout.decode("utf-8", errors="replace"))
        decision = acceptance(staged_zip, entries, manifest, probe.stdout)
        sha_path, ledger_path, log_path = sidecars(staged_zip)
        sha_path.write_text(f"{decision['archive_sha256']}  {path.name}\n", encoding="ascii")
        ledger_path.write_bytes(json_bytes(decision))
        log_path.write_bytes(probe.stdout)
        verify(staged_zip)
        for original, target in zip((staged_zip, *sidecars(staged_zip)), (path, *sidecars(path)), strict=True):
            original.rename(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--report", type=Path, default=DEFAULT_REPORT)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    try:
        if args.verify_only:
            verify(args.out)
        else:
            export(args.out, args.report)
    except (OSError, KeyError, ValueError, BadZipFile) as error:
        parser.exit(1, f"RC6.1 review export failed: {error}\n")
    print(f"PASS: RC6.1 review archive verified at {args.out}")


if __name__ == "__main__":
    main()
