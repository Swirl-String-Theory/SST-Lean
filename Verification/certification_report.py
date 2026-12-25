"""Derive certificate claims from the checks that ran."""

import json
from pathlib import Path
from tempfile import NamedTemporaryFile


AUTOMATED_CHECKS = {
    "G0": ("registry", "source_content"),
    "G1": ("constant_inventory",),
    "G2": ("build", "toolchain_pins", "kernel_replay"),
    "G3": ("build", "axiom_and_placeholder_audit"),
    "G4": ("axiom_and_placeholder_audit",),
    "G6": ("boundary_examples", "negative_regressions"),
}
CHECKS = sorted({name for names in AUTOMATED_CHECKS.values() for name in names}
                | {"cache_bootstrap", "dependency_audit", "fine_structure_dependency_audit",
                   "route_b_dependency_audit", "twisted_core_dependency_audit",
                   "t045_independent_fs_dependency_audit"})
EXTERNAL_GATES = {
    "G7": "Independent review",
    "G8": "Workbench numerical parity",
    "G9": "Empirical validation",
}
TRUSTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT_PROOF_STATUS = {1: "VERIFIED", 2: "PROOF_DECLARED"}


def new_report(offline, bootstrap):
    return {
        "schema_version": 2,
        "mode": {"offline": offline, "bootstrap": bootstrap},
        "checks": {name: "NOT_RUN" for name in CHECKS},
        "theorems": [],
    }


def gate_status(statuses):
    if "FAIL" in statuses:
        return "FAIL"
    if all(status == "PASS" for status in statuses):
        return "PASS"
    return "PARTIAL" if "PASS" in statuses else "NOT_RUN"


def claims(report):
    checks = report["checks"]
    gates = {gate: {"status": gate_status([checks[name] for name in names])}
             for gate, names in AUTOMATED_CHECKS.items()}
    routes = report.get("dependency_audit", {})
    alpha = report.get("fine_structure_dependency_audit", {})
    route_b = report.get("route_b_dependency_audit", {})
    twist = report.get("twisted_core_dependency_audit", {})
    t045 = report.get("t045_independent_fs_dependency_audit", {})
    alpha_exec = checks.get("fine_structure_dependency_audit", "NOT_RUN")
    route_b_exec = checks.get("route_b_dependency_audit", "NOT_RUN")
    twist_exec = checks.get("twisted_core_dependency_audit", "NOT_RUN")
    t045_exec = checks.get("t045_independent_fs_dependency_audit", "NOT_RUN")
    gates["G5"] = {
        "audit_execution": checks["dependency_audit"],
        "canonical_mass_route": routes.get("canonical", {}).get("status", "NOT_RUN"),
        "independent_mass_route": routes.get("independent", {}).get("status", "NOT_RUN"),
        "fine_structure_audit_execution": alpha_exec,
        "canonical_alpha_route": alpha.get("canonical", {}).get("status", "NOT_RUN"),
        "independent_alpha_route": alpha.get("independent", {}).get("status", "NOT_RUN"),
        "route_b_audit_execution": route_b_exec,
        "canonical_route_b_geometry": route_b.get("canonical", {}).get("status", "NOT_RUN"),
        "independent_route_b_candidate": route_b.get("independent", {}).get("status", "NOT_RUN"),
        "twisted_core_audit_execution": twist_exec,
        "canonical_twist_route": twist.get("canonical", {}).get("status", "NOT_RUN"),
        "independent_twist_route": twist.get("independent", {}).get("status", "NOT_RUN"),
        "t045_audit_execution": t045_exec,
        "calibrated_geometric_leading": t045.get("canonical", {}).get("status", "NOT_RUN"),
        "independent_fine_structure": t045.get("independent", {}).get("status", "NOT_RUN"),
        "physical_closure": "UNRESOLVED",
    }
    gates.update({gate: {"status": "NOT_RUN", "description": text}
                  for gate, text in EXTERNAL_GATES.items()})
    applicable = [checks[name] for name in CHECKS if name != "cache_bootstrap"
                  or report["mode"]["bootstrap"]]
    return gates, gate_status(applicable)


def validate_report(report):
    schema = report["schema_version"]
    if type(schema) is not int or schema not in REPORT_PROOF_STATUS:
        raise ValueError("Unsupported certification report schema")
    checks = report["checks"]
    if checks.keys() != set(CHECKS) or any(v not in {"PASS", "FAIL", "NOT_RUN"} for v in checks.values()):
        raise ValueError("Invalid execution status for certification checks")
    if report["mode"]["offline"] and checks["source_content"] != "NOT_RUN":
        raise ValueError("Offline certification cannot claim source verification")
    if not report["mode"]["bootstrap"] and checks["cache_bootstrap"] != "NOT_RUN":
        raise ValueError("Non-bootstrap certification cannot claim a cache bootstrap")
    if checks["kernel_replay"] == "PASS":
        modules = report.get("kernel_modules", [])
        if "SST" not in modules or modules != sorted(set(modules)):
            raise ValueError("Completed kernel replay requires a module inventory")
    gates, execution = claims(report)
    if (report["gates"], report["execution_status"]) != (gates, execution):
        raise ValueError("Certification claims differ from observed checks")
    if checks["dependency_audit"] == "PASS":
        audit = report.get("dependency_audit", {})
        if (audit.get("canonical", {}).get("status"), audit.get("independent", {}).get("status")) != (
            "TARGET_DEPENDENT", "UNRESOLVED"
        ):
            raise ValueError("Invalid G5 route claim for the mass baseline")
    elif "dependency_audit" in report:
        raise ValueError("Route results require a completed dependency audit")
    if checks.get("fine_structure_dependency_audit") == "PASS":
        alpha = report.get("fine_structure_dependency_audit", {})
        if (alpha.get("canonical", {}).get("status"), alpha.get("independent", {}).get("status")) != (
            "TARGET_DEPENDENT", "UNRESOLVED"
        ):
            raise ValueError("Invalid G5-alpha route claim for the fine-structure baseline")
    elif "fine_structure_dependency_audit" in report:
        raise ValueError("Route results require a completed fine-structure dependency audit")
    if checks.get("route_b_dependency_audit") == "PASS":
        route_b = report.get("route_b_dependency_audit", {})
        if (route_b.get("canonical", {}).get("status"), route_b.get("independent", {}).get("status")) != (
            "TARGET_DEPENDENT", "UNRESOLVED"
        ):
            raise ValueError("Invalid G5-routeB claim for the Route-B alpha baseline")
    elif "route_b_dependency_audit" in report:
        raise ValueError("Route results require a completed Route-B dependency audit")
    if checks.get("twisted_core_dependency_audit") == "PASS":
        twist = report.get("twisted_core_dependency_audit", {})
        if (twist.get("canonical", {}).get("status"), twist.get("independent", {}).get("status")) != (
            "TARGET_DEPENDENT", "UNRESOLVED"
        ):
            raise ValueError("Invalid G5-twist claim for the TwistedCore baseline")
    elif "twisted_core_dependency_audit" in report:
        raise ValueError("Route results require a completed TwistedCore dependency audit")
    if checks.get("t045_independent_fs_dependency_audit") == "PASS":
        t045 = report.get("t045_independent_fs_dependency_audit", {})
        if (t045.get("canonical", {}).get("status"), t045.get("independent", {}).get("status")) != (
            "TARGET_DEPENDENT", "UNRESOLVED"
        ):
            raise ValueError("Invalid G5-T045 claim for Independent Fine Structure baseline")
    elif "t045_independent_fs_dependency_audit" in report:
        raise ValueError("Route results require a completed T045 Independent Fine Structure audit")
    for theorem in report["theorems"]:
        status, kernel = proof_execution(checks, theorem, schema)
        if theorem.get("formal_verification_execution") != status or theorem["empirical_status"] != "NOT_RUN":
            raise ValueError(f"Invalid certification claim for {theorem['id']}")
        if schema >= 2 and theorem.get("kernel_checked") != kernel:
            raise ValueError(f"Invalid kernel status for {theorem['id']}")
    if schema >= 2 and "formal_integrity_counts" in report:
        if not _formal_integrity_counts_match(
            report["formal_integrity_counts"], formal_integrity_counts(report["theorems"])
        ):
            raise ValueError("Invalid formal integrity counts")
    if checks["axiom_and_placeholder_audit"] == "PASS":
        declarations = [d for theorem in report["theorems"] for d in theorem["declarations"]]
        if not declarations or any(not isinstance(d["axioms"], list)
                                   or not set(d["axioms"]) <= TRUSTED_AXIOMS for d in declarations):
            raise ValueError("Completed axiom audit requires authorized declaration dependencies")


def _formal_integrity_counts_match(observed, expected):
    if observed == expected:
        return True
    # Historical schema-2 certificates predating declaration kind "definition"
    # omit the "definitions" field when no definitions are registered.
    if (isinstance(observed, dict) and "definitions" not in observed
            and expected["definitions"] == 0):
        legacy = {key: value for key, value in expected.items() if key != "definitions"}
        return observed == legacy
    return False


def _declaration_name(entry):
    return entry["name"] if isinstance(entry, dict) else entry


ALLOWED_DECLARATION_KINDS = frozenset({
    "substantive_proof", "conditional_reduction", "constructive_witness", "identity",
    "hypothesis_echo", "alias", "metadata", "definition", "UNCLASSIFIED",
})


def proof_execution(checks, theorem, schema):
    if theorem["formal_proof_status"] == "UNRESOLVED":
        return "NOT_RUN", "NOT_APPLICABLE"
    if theorem["formal_proof_status"] != REPORT_PROOF_STATUS[schema]:
        raise ValueError(f"Invalid proof inventory status for {theorem['id']}")
    execution = gate_status([checks[name] for gate in ("G2", "G3", "G4")
                             for name in AUTOMATED_CHECKS[gate]])
    return execution, "KERNEL_CHECKED" if execution == "PASS" else "NOT_KERNEL_CHECKED"


def formal_integrity_counts(theorems):
    """Separate KERNEL_CHECKED / proof / identity / alias / unresolved counts (amendment F / RC2).

    Untagged declarations default to UNCLASSIFIED. Substantive-proof statistics must not be
    published as complete while any UNCLASSIFIED declarations remain.
    """
    declared = [t for t in theorems if t.get("formal_proof_status") in REPORT_PROOF_STATUS.values()]
    unresolved = [t for t in theorems if t.get("formal_proof_status") == "UNRESOLVED"]
    decl_names = [_declaration_name(d) for t in declared for d in t.get("declarations", [])]
    obligations = [o for t in theorems for o in t.get("unresolved_obligations", [])]
    kinds = dict.fromkeys(ALLOWED_DECLARATION_KINDS, 0)
    for theorem in declared:
        kind_map = theorem.get("declaration_kinds", {})
        for entry in theorem.get("declarations", []):
            name = _declaration_name(entry)
            kind = kind_map.get(name, "UNCLASSIFIED")
            if kind not in ALLOWED_DECLARATION_KINDS:
                kind = "UNCLASSIFIED"
            kinds[kind] += 1
    unclassified = kinds["UNCLASSIFIED"]
    substance_complete = unclassified == 0
    return {
        "declared_theorem_families": len(declared),
        "kernel_checked_theorem_families": sum(t.get("kernel_checked") == "KERNEL_CHECKED" for t in declared),
        "unresolved_theorem_families": len(unresolved),
        "registered_declarations": len(decl_names),
        "unresolved_obligation_entries": len(obligations),
        "substantive_proofs": kinds["substantive_proof"],
        "conditional_reductions": kinds["conditional_reduction"],
        "constructive_witnesses": kinds["constructive_witness"],
        "identities": kinds["identity"],
        "hypothesis_echoes": kinds["hypothesis_echo"],
        "aliases": kinds["alias"],
        "metadata_statements": kinds["metadata"],
        "definitions": kinds["definition"],
        "UNCLASSIFIED": unclassified,
        "proof_substance_statistics_complete": substance_complete,
        "note": (
            "KERNEL_CHECKED is derived per declared family from G2–G4 execution and is "
            "distinct from Canon fidelity, theorem kind, non-vacuity, and empirical_status. "
            "Untagged declarations default to UNCLASSIFIED. "
            "Do not publish inflated substantive-proof statistics while UNCLASSIFIED > 0."
        ),
    }


def write_report(path, report):
    report["gates"], report["execution_status"] = claims(report)
    checks = report["checks"]
    for theorem in report["theorems"]:
        theorem["formal_verification_execution"], theorem["kernel_checked"] = proof_execution(
            checks, theorem, report["schema_version"])
    report["formal_integrity_counts"] = formal_integrity_counts(report.get("theorems", []))
    validate_report(report)
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = None
    try:
        with NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n", dir=path.parent, delete=False) as file:
            temporary = Path(file.name)
            json.dump(report, file, ensure_ascii=False, indent=2, sort_keys=True, allow_nan=False)
            file.write("\n")
        temporary.replace(path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
