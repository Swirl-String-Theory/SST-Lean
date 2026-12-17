"""RC10 PO-PROV-LEAN-DEP: Lean-level declaration dependency audit.

Targets proposed INDEPENDENT_CANDIDATE / REGISTRY_ONLY families. Scans the
Lean sources that declare listed registry endpoints for calibrated-constant
tokens (m_e, alpha, CODATA, etc.). Module import graphs alone are insufficient;
this is declaration-text evidence, not a kernel proof of independence.

Writes Integration/RC10_LEAN_DECLARATION_DEPENDENCY_AUDIT.json (+ .md).
Does not mutate THEOREM_REGISTRY provenance fields.
"""
from __future__ import annotations

import json
import re
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT / "Integration"
SST = ROOT / "SST"

CALIBRATED_TOKENS = [
    (r"\bm_e\b", "measured_electron_mass_symbol"),
    (r"\bme\b", "me_token_ambiguous"),
    (r"\balpha\b", "alpha_token"),
    (r"\\alpha\b", "latex_alpha"),
    (r"\bCODATA\b", "CODATA"),
    (r"\bhbar\b", "hbar"),
    (r"\bħ\b", "hbar_unicode"),
    (r"\br_c\b", "classical_or_core_radius_symbol"),
    (r"\bv_\*\b", "v_star"),
    (r"electron.?mass", "electron_mass_phrase"),
    (r"fine.?structure", "fine_structure_phrase"),
    (r"anomaly", "anomaly_phrase"),
]

# Families with proposed independence / registry-only status under provisional intake.
TARGET_PROPOSED = {"INDEPENDENT_CANDIDATE", "REGISTRY_ONLY"}


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text if text.endswith("\n") else text + "\n", encoding="utf-8", newline="\n")


def write_json(path: Path, obj) -> None:
    write(path, json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False))


def lean_files() -> list[Path]:
    return sorted(SST.rglob("*.lean"))


def find_decl_sites(decl_name: str, files: list[Path]) -> list[dict]:
    """Locate `def`/`theorem`/`lemma`/`structure` lines for a fully-qualified name."""
    short = decl_name.split(".")[-1]
    # Match Lean declaration headers; ignore comments roughly via line start.
    pat = re.compile(
        rf"^(?:noncomputable\s+|private\s+|protected\s+)*"
        rf"(?:def|theorem|lemma|structure|inductive|class|abbrev|instance)\s+{re.escape(short)}\b"
    )
    hits = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        for i, line in enumerate(text.splitlines(), start=1):
            if pat.match(line.strip()) or pat.match(line):
                hits.append(
                    {
                        "path": path.relative_to(ROOT).as_posix(),
                        "line": i,
                        "header": line.strip()[:160],
                    }
                )
    return hits


def scan_file_tokens(path: Path) -> list[dict]:
    text = path.read_text(encoding="utf-8")
    findings = []
    for pattern, label in CALIBRATED_TOKENS:
        for m in re.finditer(pattern, text, flags=re.IGNORECASE):
            # Skip matches inside pure import lines for alpha in module names? keep all.
            line_no = text.count("\n", 0, m.start()) + 1
            line = text.splitlines()[line_no - 1].strip()
            findings.append(
                {
                    "label": label,
                    "pattern": pattern,
                    "line": line_no,
                    "snippet": line[:200],
                    "match": m.group(0),
                }
            )
    return findings


def extract_imports(path: Path) -> list[str]:
    imports = []
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if s.startswith("import "):
            imports.append(s[len("import ") :].strip())
        elif s and not s.startswith("-") and not s.startswith("/-") and imports:
            # stop after first non-import block once imports started
            if not s.startswith("import"):
                break
    return imports


def main() -> None:
    proposed = json.loads(
        (INTEGRATION / "RC8_PROVENANCE_REGISTRY_PROPOSED.json").read_text(encoding="utf-8")
    )
    registry = json.loads((ROOT / "THEOREM_REGISTRY.json").read_text(encoding="utf-8"))
    files = lean_files()
    by_id = {t["id"]: t for t in registry["theorems"]}

    targets = [
        e for e in proposed.get("entries") or [] if e.get("proposed") in TARGET_PROPOSED
    ]

    family_reports = []
    for entry in targets:
        tid = entry["id"]
        th = by_id.get(tid) or {}
        decls = list(th.get("declarations") or [])
        # Cap deep scan to keep audit actionable; prioritize FiniteCore / named endpoints.
        sample = decls
        if len(sample) > 40:
            # Prefer finite-core / helicity / moment keywords, then first 40.
            keyed = [
                d
                for d in decls
                if any(
                    k in d
                    for k in (
                        "kineticEnergy",
                        "biotSavart",
                        "Helicity",
                        "Impulse",
                        "Moment",
                        "Ruban",
                        "currentCorrection",
                    )
                )
            ]
            sample = (keyed + [d for d in decls if d not in keyed])[:40]

        decl_reports = []
        file_set: set[str] = set()
        for decl in sample:
            sites = find_decl_sites(decl, files)
            for site in sites:
                file_set.add(site["path"])
            decl_reports.append(
                {
                    "declaration": decl,
                    "sites": sites,
                    "found": bool(sites),
                }
            )

        file_audits = []
        calibrated_hits = 0
        for rel in sorted(file_set):
            path = ROOT / rel
            tokens = scan_file_tokens(path)
            # Filter highly ambiguous `me` inside identifiers like `Measure` — keep only word me.
            tokens = [t for t in tokens if t["label"] != "me_token_ambiguous"]
            calibrated_hits += len(tokens)
            file_audits.append(
                {
                    "path": rel,
                    "imports": extract_imports(path),
                    "calibrated_token_hits": tokens,
                    "hit_count": len(tokens),
                }
            )

        missing = [d["declaration"] for d in decl_reports if not d["found"]]
        family_reports.append(
            {
                "theorem_id": tid,
                "proposed_provenance": entry.get("proposed"),
                "live_provenance": entry.get("live"),
                "rationale_excerpt": (entry.get("rationale") or "")[:240],
                "declaration_count_registry": len(decls),
                "declarations_sampled": len(sample),
                "declarations_missing_in_lean_scan": missing,
                "source_files": sorted(file_set),
                "file_audits": file_audits,
                "calibrated_token_hit_total": calibrated_hits,
                "lean_audit_status": (
                    "NO_CALIBRATED_TOKENS_IN_SAMPLED_SOURCES"
                    if calibrated_hits == 0 and file_set
                    else (
                        "CALIBRATED_TOKENS_PRESENT"
                        if calibrated_hits
                        else "NO_SOURCE_FILES_RESOLVED"
                    )
                ),
                "note": (
                    "Absence of calibrated tokens in sampled declaration sources supports "
                    "continued INDEPENDENT_CANDIDATE / REGISTRY_ONLY *proposal* only; "
                    "does not certify physical independence or apply provenance to the registry."
                ),
            }
        )

    report = {
        "schema_version": 1,
        "issued_utc": utc_now(),
        "obligation_id": "PO-PROV-LEAN-DEP",
        "application_status": "PROPOSED_NOT_APPLIED",
        "scope": {
            "proposed_classes": sorted(TARGET_PROPOSED),
            "method": (
                "Locate registry declarations in SST/**/*.lean; scan those files for "
                "calibrated-constant token patterns; record imports. Not a kernel audit."
            ),
            "global_blocker": False,
        },
        "families": family_reports,
        "summary": {
            "families_audited": len(family_reports),
            "families_no_calibrated_tokens": sum(
                1
                for f in family_reports
                if f["lean_audit_status"] == "NO_CALIBRATED_TOKENS_IN_SAMPLED_SOURCES"
            ),
            "families_with_calibrated_tokens": sum(
                1
                for f in family_reports
                if f["lean_audit_status"] == "CALIBRATED_TOKENS_PRESENT"
            ),
            "families_unresolved_sources": sum(
                1
                for f in family_reports
                if f["lean_audit_status"] == "NO_SOURCE_FILES_RESOLVED"
            ),
        },
    }

    write_json(INTEGRATION / "RC10_LEAN_DECLARATION_DEPENDENCY_AUDIT.json", report)

    lines = [
        "# RC10 Lean declaration dependency audit (PO-PROV-LEAN-DEP)",
        "",
        f"**Issued:** {report['issued_utc']}",
        "**Status:** evidence for provisional provenance; **PROPOSED_NOT_APPLIED**",
        "",
        "This audit scans Lean sources that host sampled registry declarations for",
        "calibrated-constant tokens. It does **not** mutate `THEOREM_REGISTRY.json`",
        "and is **not** a global blocker for target-free symbolic mathematics.",
        "",
        "## Summary",
        "",
        f"- Families audited: {report['summary']['families_audited']}",
        f"- No calibrated tokens in sampled sources: {report['summary']['families_no_calibrated_tokens']}",
        f"- Calibrated tokens present: {report['summary']['families_with_calibrated_tokens']}",
        f"- Unresolved sources: {report['summary']['families_unresolved_sources']}",
        "",
    ]
    for fam in family_reports:
        lines.append(f"## {fam['theorem_id']} (`{fam['proposed_provenance']}`)")
        lines.append("")
        lines.append(f"- Lean audit status: **{fam['lean_audit_status']}**")
        lines.append(f"- Sampled decls: {fam['declarations_sampled']} / {fam['declaration_count_registry']}")
        lines.append(f"- Source files: {', '.join(fam['source_files']) or '(none)'}")
        if fam["declarations_missing_in_lean_scan"]:
            miss = ", ".join(fam["declarations_missing_in_lean_scan"][:8])
            extra = len(fam["declarations_missing_in_lean_scan"]) - 8
            lines.append(f"- Missing in scan (sample): {miss}" + (f" … +{extra}" if extra > 0 else ""))
        if fam["calibrated_token_hit_total"]:
            lines.append(f"- Calibrated token hits: {fam['calibrated_token_hit_total']}")
            for fa in fam["file_audits"]:
                if not fa["hit_count"]:
                    continue
                lines.append(f"  - `{fa['path']}` ({fa['hit_count']})")
                for hit in fa["calibrated_token_hits"][:5]:
                    lines.append(f"    - L{hit['line']} `{hit['match']}` ({hit['label']})")
        lines.append("")
    write(INTEGRATION / "RC10_LEAN_DECLARATION_DEPENDENCY_AUDIT.md", "\n".join(lines))
    print(json.dumps(report["summary"], indent=2))


if __name__ == "__main__":
    main()
