"""Read and adopt the original SST-Lean release artifacts without rewriting them."""

import argparse
import shutil
from pathlib import Path
from zipfile import ZipFile

import export_rc3 as rc3
import export_rc4 as rc4
import export_rc5 as rc5
import export_rc6 as rc6
import export_rc6_1_review_archive as rc61
from certify import ROOT, normalized
from export_rc3 import json_bytes, parse, sha


SCOPE = {
    "RC3": (586, "Formal integrity remediation"),
    "RC4": (633, "Exact Hopf geometry and regular fibers"),
    "RC5": (662, "Unconditional Hopf integral"),
    "RC6": (664, "Formal integrity and EulerBridge"),
    "RC6.1": (669, "Ruban embedding, native frame and width invariance"),
    "RC6.1-remediation": (675, "Exact native Ruban self-linking and export remediation"),
}


def load_zip(path):
    with ZipFile(path) as bundle:
        names = bundle.namelist()
        if len(set(names)) != len(names):
            raise ValueError(f"Duplicate members in original archive {path}")
        return {name: bundle.read(name) for name in names if not name.endswith("/")}


def archive_origin(path):
    try:
        return path.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        return str(path.resolve())


def inspect_legacy(identifier, count, scope, source, certificate, originals, limitations):
    cert = parse(certificate)
    rc6.validate_report(cert)
    registry = parse(source["THEOREM_REGISTRY.json"])
    names = {name for family in registry["theorems"] for name in family["declarations"]}
    bound = {item["name"] for family in cert["theorems"] for item in family["declarations"]}
    if len(names) != count or names != bound:
        raise ValueError(f"Original registry or certificate count differs for {identifier}")
    for name, digest in cert["local_sha256_lf"].items():
        if name not in source or sha(normalized(source[name])) != digest:
            raise ValueError(f"Original certificate/source discrepancy for {identifier}: {name}")
    return {
        "release": f"v0.3.1-{identifier}", "scope": scope, "kind": "historical",
        "registered_declarations": count, "certificate_sha256": sha(certificate),
        "source_binding": "PASS", "historical_certification": cert["execution_status"],
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED", "RELEASE_QUALIFIED": False,
        "original_artifacts": {p.name: {"origin": archive_origin(p), "bytes": p.stat().st_size,
                                        "sha256": sha(p.read_bytes())} for p in originals},
        "limitations": limitations,
    }


def discover(rc3_dir):
    archive = ROOT / ".archive"
    for tag, folder, verify, cert_name in (
        ("RC3", rc3_dir, rc3.verify_export, "rc3-final.json"),
        ("RC4", archive / "SST-Lean_v0.3.1-RC4-t012-hopf", rc4.verify_export, "rc4-t012-hopf-final.json"),
        ("RC5", archive / "SST-Lean_v0.3.1-RC5-t012-hopf-integral", rc5.verify_export,
         "rc5-t012-hopf-integral-final.json"),
        ("RC6", archive / "SST-Lean_v0.3.1-RC6-formal-integrity", rc6.verify_export, "rc6-linux.json"),
    ):
        count, scope = SCOPE[tag]
        if not (folder / "EXPORT_INDEX.json").is_file():
            yield tag, [], {"release": f"v0.3.1-{tag}", "scope": scope, "source_binding": "UNAVAILABLE",
                            "limitations": [f"Original export index unavailable at {folder}"]}
            continue
        verify(folder)
        idx = parse((folder / "EXPORT_INDEX.json").read_bytes())["archives"]
        paths = sorted(p for p in folder.iterdir() if p.is_file())
        source = load_zip(folder / idx["SOURCE"]["file"])
        report = load_zip(folder / idx["CERTIFICATION_EVIDENCE"]["file"])[cert_name]
        yield tag, paths, inspect_legacy(tag, count, scope, source, report, paths, [
            "Original split export. A unified REVIEW and COMPLETE archive were not issued for this release."
        ])
    for tag, cert_name in (("RC6.1", ".lake/certification/t036-ruban-width-invariance.json"),
                           ("RC6.1-remediation", rc61.CERTIFICATE)):
        count, scope = SCOPE[tag]
        suffix = "-remediation" if tag.endswith("-remediation") else ""
        path = archive / f"v0.3.1-RC6.1-t001-t053{suffix}.zip"
        if not path.is_file():
            yield tag, [], {"release": f"v0.3.1-{tag}", "scope": scope, "source_binding": "UNAVAILABLE",
                            "limitations": [f"Original review archive unavailable at {path}"]}
            continue
        if suffix:
            rc61.verify(path)
            paths = [path, *rc61.sidecars(path)]
            source, _ = rc61.read_bundle(path)
            limitations = ["Original monolithic review ZIP with source, embedded certificate and isolated regression receipt."]
        else:
            sidecar = path.with_suffix(".zip.sha256")
            if sidecar.read_text(encoding="ascii").split() != [sha(path.read_bytes()), path.name]:
                raise ValueError("Initial RC6.1 sidecar mismatch")
            paths = [path, sidecar]
            source = {n.removeprefix(rc61.PREFIX + "/"): raw for n, raw in load_zip(path).items()}
            missing = sorted(set(rc61.HISTORICAL_FIXTURES) - source.keys())
            limitations = ["Original monolithic review ZIP. Isolated regressions lack the following required fixtures: "
                           + ", ".join(missing)] if missing else ["Original monolithic review ZIP."]
        yield tag, paths, inspect_legacy(tag, count, scope, source, source[cert_name], paths, limitations)


def put_if_identical(path, raw):
    if path.exists():
        if path.read_bytes() != raw:
            raise FileExistsError(f"Historical artifact differs at {path}")
    else:
        with path.open("xb") as stream:
            stream.write(raw)


def adopt(series, rc3_dir):
    results = list(discover(rc3_dir))
    series.mkdir(parents=True, exist_ok=True)
    catalogue = series / "RELEASE_HISTORY.json"
    history = parse(catalogue.read_bytes()) if catalogue.exists() else {"schema_version": 1, "releases": {}}
    for tag, originals, record in results:
        destination = series / tag
        destination.mkdir(exist_ok=True)
        for p in originals:
            put_if_identical(destination / p.name, p.read_bytes())
        put_if_identical(destination / "RELEASE_METADATA.json", json_bytes(record))
        history["releases"][record["release"]] = record
        print(record["release"], record["source_binding"], record.get("registered_declarations", ""))
    if not catalogue.exists():
        put_if_identical(catalogue, json_bytes(history))
    elif parse(catalogue.read_bytes()) != history:
        raise ValueError("Existing history differs from the original historical records")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--series", type=Path, default=ROOT / "Releases/v0.3.1")
    parser.add_argument("--rc3-dir", type=Path, default=Path.home() / "Desktop/SST-Lean_v0.3.1-RC3_dist")
    args = parser.parse_args()
    adopt(args.series, args.rc3_dir)


if __name__ == "__main__":
    main()

