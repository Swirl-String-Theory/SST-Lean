"""Freeze, certify, package and verify versioned SST-Lean releases."""

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import BadZipFile

from certify import ROOT
from export_rc3 import json_bytes
from release_archive import KINDS, verify_artifact
from release_pipeline import (allocate_release, certify_candidate, output_name, prepare, read_candidate,
                              version_parts)
from release_publish import check_release, in_temp, publish, repo_size, verify_zip


def print_json(payload):
    sys.stdout.write(json_bytes(payload).decode())


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    operation = parser.add_mutually_exclusive_group()
    for flag in ("prepare", "candidate", "certify-candidate", "verify-only", "test-isolated"):
        operation.add_argument("--" + flag, type=Path)
    operation.add_argument("--dry-run", action="store_true")
    operation.add_argument("--allocate", action="store_true")
    parser.add_argument("--version")
    parser.add_argument("--scope")
    parser.add_argument("--parent")
    parser.add_argument("--series", type=Path)
    parser.add_argument("--evidence-dir", type=Path)
    parser.add_argument("--certification-evidence", type=Path, action="append", default=[])
    parser.add_argument("--dependency-cache", type=Path)
    parser.add_argument("--with-lean", action="store_true")
    selector = parser.add_mutually_exclusive_group()
    for flag, kind in zip(("source-only", "certification-only", "numerical-only", "review", "complete"), KINDS, strict=True):
        selector.add_argument("--" + flag, dest="artifact", action="store_const", const=kind)
    args = parser.parse_args(argv)
    try:
        if args.allocate:
            if not args.version or not args.parent or not args.scope:
                parser.error("--allocate requires --version, --parent, and --scope")
            series_id, _, _, _ = version_parts(args.version)
            series = (args.series or ROOT / "Releases" / series_id).resolve()
            print(allocate_release(args.version, args.parent, args.scope, series))
            return 0
        if args.verify_only:
            path = args.verify_only.resolve()
            if path.is_dir():
                print_json(check_release(path))
            else:
                files, manifest = verify_zip(path)
                print_json({"archive": str(path), "release": manifest["release"], "kind": manifest["kind"],
                            "files": len(files), "status": "PASS"})
            return 0
        if args.certify_candidate:
            if not args.evidence_dir:
                parser.error("--certify-candidate requires --evidence-dir")
            report = certify_candidate(args.certify_candidate.resolve(), args.evidence_dir, args.dependency_cache)
            print_json({"status": report["execution_status"], "kernel_modules": len(report["kernel_modules"]),
                        "evidence": str(args.evidence_dir.resolve())})
            return 0
        if args.test_isolated:
            files, manifest = verify_zip(args.test_isolated.resolve())
            if manifest["kind"] not in {"SOURCE", "REVIEW"}:
                parser.error("--test-isolated expects SOURCE or REVIEW")
            tests, log = in_temp(files)
            print(log.decode(errors="replace").rstrip())
            print_json(tests)
            if args.with_lean:
                if manifest["kind"] != "SOURCE" or not args.evidence_dir:
                    parser.error("--with-lean requires SOURCE and --evidence-dir")
                from export_rc3 import parse, sha
                from release_archive import fingerprint
                identity = parse(files["RELEASE_METADATA.json"])
                with TemporaryDirectory(prefix="sst-retest-") as temp:
                    folder = Path(temp)
                    name = output_name(identity["release"], "SOURCE")
                    payload = args.test_isolated.read_bytes()
                    (folder / name).write_bytes(payload)
                    (folder / "CANDIDATE.json").write_bytes(json_bytes({
                        **{k: identity[k] for k in ("release", "scope", "parent", "kind")},
                        "source_release": identity["release"], "source_file": name, "source_archive_sha256": sha(payload),
                        "source_sha256": fingerprint(files),
                    }))
                    report = certify_candidate(folder, args.evidence_dir, args.dependency_cache)
                    print_json({"LEAN_BUILD": report["checks"]["build"], "KERNEL_REPLAY": report["checks"]["kernel_replay"],
                                "AXIOM_AUDIT": report["checks"]["axiom_and_placeholder_audit"]})
            return 0
        version = read_candidate(args.candidate)[0]["release"] if args.candidate else args.version
        if not version:
            parser.error("--version is required when no frozen candidate or archive is supplied")
        series_id, slug, _, _ = version_parts(version)
        series = (args.series or ROOT / "Releases" / series_id).resolve()
        target = series / slug
        if args.candidate:
            target = publish(args.candidate.resolve(), [p.resolve() for p in args.certification_evidence], series)
        elif args.prepare:
            print(prepare(version, series, args.prepare.resolve(), args.scope, args.parent))
            return 0
        elif args.dry_run:
            with TemporaryDirectory(prefix="sst-release-inventory-") as temp:
                frozen = target / output_name(version, "SOURCE") if target.is_dir() else prepare(
                    version, series, Path(temp) / "candidate", args.scope, args.parent)
                files, manifest, _ = verify_artifact(frozen, "SOURCE")
                print_json({"release": version, "source_files": manifest["files"], "compressed_bytes": frozen.stat().st_size,
                            "repository_size": repo_size(ROOT, files)})
            return 0
        elif not target.exists():
            if args.artifact == "SOURCE":
                folder = args.evidence_dir or ROOT / ".lake/release-runs" / slug / "candidate"
                print(prepare(version, series, folder.resolve(), args.scope, args.parent))
                return 0
            run_root = ROOT / ".lake/release-runs"
            run_root.mkdir(parents=True, exist_ok=True)
            from tempfile import mkdtemp
            run = Path(mkdtemp(prefix=slug + "-", dir=run_root))
            prepare(version, series, run / "candidate", args.scope, args.parent)
            certify_candidate(run / "candidate", run / "certification", args.dependency_cache)
            target = publish(run / "candidate", [run / "certification"], series)
        recorded = check_release(target)
        if args.artifact:
            print_json({**recorded["archives"][args.artifact], "directory": str(target)})
        else:
            print_json({"directory": str(target), "release": version, "archives": recorded["archives"]})
        return 0
    except (OSError, ValueError, KeyError, TypeError, BadZipFile) as exc:
        print(f"Release operation failed: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
