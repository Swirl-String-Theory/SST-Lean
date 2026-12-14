"""Deterministic SST-Lean archives with exact-byte manifests and safe extraction."""

from io import BytesIO
from pathlib import Path, PurePosixPath
import re
import stat
import unicodedata
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from certify import normalized
from export_rc3 import json_bytes, parse, sha


MANIFEST = "ARTIFACT_MANIFEST.json"
METADATA = "RELEASE_METADATA.json"
CORE_KINDS = ("SOURCE", "CERTIFICATION_EVIDENCE", "NUMERICAL_EVIDENCE")
KINDS = (*CORE_KINDS, "REVIEW", "COMPLETE")
CACHE_DIRS = {".git", "__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache", ".venv", "venv",
              "node_modules", ".idea", ".vscode", ".elan", ".mypy", ".cache"}
GENERATED = {".olean", ".ilean", ".o", ".obj", ".pyc", ".pyo", ".exe", ".dll", ".so", ".dylib",
             ".a", ".lib", ".dmp", ".pdb"}
WINDOWS_DEVICE = re.compile(r"(?:CON|PRN|AUX|NUL|COM[1-9¹²³]|LPT[1-9¹²³])(?:\.|$)", re.IGNORECASE)


def canonical_hash(value):
    return sha(json_bytes(value))


def file_record(data):
    return {"bytes": len(data), "sha256": sha(data)}


def mathematical_path(name):
    return (name == "SST.lean" or (name.startswith("SST/") and name.endswith(".lean"))
            or name == "EulerBridge/SSTEulerBridge.lean"
            or (name.startswith("EulerBridge/SSTEulerBridge/") and name.endswith(".lean")))


def fingerprint(files, predicate=lambda name: True):
    return canonical_hash({name: sha(raw) for name, raw in files.items() if predicate(name)})


def excluded_reason(name):
    path = PurePosixPath(name)
    if CACHE_DIRS.intersection(part.lower() for part in path.parts):
        return "repository metadata, tool cache or virtual environment"
    if any(part.lower().startswith((".tmp", ".release-stage")) for part in path.parts):
        return "temporary files"
    for i, part in enumerate(path.parts):
        if part.lower() == ".lake" and path.parts[i + 1:i + 2] != ("certification",):
            return "generated Lake artifacts or reconstructable pinned dependencies"
    if path.suffix.lower() in GENERATED:
        return "generated binary or compiler artifact"
    if (path.name.lower() in {".env", "credentials.json", ".ds_store", "thumbs.db", "id_ed25519", "id_rsa"}
            or (path.name.lower().startswith(".env.") and not path.name.lower().endswith((".example", ".sample")))
            or path.suffix.lower() in {".pem", ".key", ".pfx"}):
        return "private configuration or operating-system metadata"
    return None


def check_names(names):
    seen = set()
    directories = {}
    for name in names:
        parts = name.split("/")
        if any(not p or p in {".", ".."} or p[-1] in " ." or WINDOWS_DEVICE.match(p)
               or any(ord(c) < 32 or c in '\\:<>"|?*' for c in p) for p in parts):
            raise ValueError(f"Unsafe archive member: {name!r}")
        key = unicodedata.normalize("NFC", name).casefold()
        if key in seen:
            raise ValueError(f"Duplicate or case-ambiguous archive member: {name}")
        seen.add(key)
        for parent in PurePosixPath(name).parents:
            exact = parent.as_posix()
            normalized_parent = unicodedata.normalize("NFC", exact).casefold()
            if directories.setdefault(normalized_parent, exact) != exact:
                raise ValueError(f"Case-ambiguous archive directory: {exact}")
    for key in seen:
        if any(parent.as_posix() in seen for parent in PurePosixPath(key).parents):
            raise ValueError(f"Archive file shadows a directory: {key}")


def read_zip(payload):
    """Validate even when reading an original ZIP without a unified manifest."""
    with ZipFile(BytesIO(payload) if isinstance(payload, bytes) else payload) as bundle:
        entries = bundle.infolist()
        check_names([item.orig_filename for item in entries])
        for item in entries:
            unix_type = stat.S_IFMT(item.external_attr >> 16)
            if item.is_dir() or item.orig_filename != item.filename or unix_type not in {0, stat.S_IFREG}:
                raise ValueError(f"Non-regular archive member: {item.orig_filename!r}")
            if item.flag_bits & 1:
                raise ValueError(f"Encrypted archive member: {item.filename}")
        # ZipFile.read checks CRC on the exact bytes being checked and extracted.
        return {item.filename: bundle.read(item) for item in entries}


def member(data, role, origin, required=True, provenance=None):
    return data, {"role": role, "required": required, "origin": origin, "provenance": provenance}


def source_members(files, origin, inherited=()):
    return {name: member(data, "source", origin, provenance="frozen historical input" if name in inherited else None)
            for name, data in files.items()}


def manifest_records(members):
    result = {}
    for name, (raw, fields) in members.items():
        rec = {**file_record(raw), **fields}
        if fields["role"] == "source":
            rec["sha256_lf"] = sha(normalized(raw))
        result[name] = rec
    return result


def write_artifact(path, release, kind, members):
    if MANIFEST in members:
        raise ValueError("Manifest cannot include itself")
    check_names([*members, MANIFEST])
    manifest = json_bytes({"schema_version": 1, "release": release, "kind": kind,
                           "files": manifest_records(members)})
    data = {n: raw for n, (raw, _) in members.items()}
    with path.open("xb") as stream, ZipFile(stream, "w", compression=ZIP_DEFLATED, compresslevel=9) as bundle:
        for name, raw in sorted((data | {MANIFEST: manifest}).items()):
            info = ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.external_attr = (stat.S_IFREG | 0o644) << 16
            bundle.writestr(info, raw, compress_type=ZIP_DEFLATED, compresslevel=9)
    verify_artifact(path, kind, release)
    return {**file_record(path.read_bytes()), "file": path.name, "members": len(data) + 1,
            "manifest_sha256": sha(manifest)}


def verify_artifact(payload, expected_kind=None, expected_release=None):
    files = read_zip(payload)
    manifest_bytes = files.pop(MANIFEST)
    manifest = parse(manifest_bytes)
    kind = manifest["kind"]
    if (manifest["schema_version"] != 1 or kind not in KINDS
            or (expected_kind and kind != expected_kind)
            or (expected_release and manifest["release"] != expected_release)
            or manifest["files"].keys() != files.keys()):
        raise ValueError("Artifact identity or manifest coverage differs")
    for name, raw in files.items():
        rec = manifest["files"][name]
        role = rec.get("role")
        if (excluded_reason(name) or (name.lower().endswith(".zip") and kind != "COMPLETE")
                or (kind == "SOURCE" and role != "source")
                or (name.startswith(".lake/") and rec.get("role") != "certification")):
            raise ValueError(f"Prohibited artifact member: {name}")
        expected = file_record(raw)
        if rec.get("role") == "source":
            expected["sha256_lf"] = sha(normalized(raw))
        if (any(rec.get(k) != v for k, v in expected.items()) or type(rec.get("required")) is not bool
                or not rec.get("role") or not rec.get("origin") or "provenance" not in rec):
            raise ValueError(f"Artifact member differs from the manifest: {name}")
    return files, manifest, sha(manifest_bytes)


def extract_files(files, directory):
    """Extract checked regular files into a newly created directory."""
    check_names(files.keys())
    directory.mkdir()
    for name, raw in files.items():
        path = directory.joinpath(*PurePosixPath(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(raw)

