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
                   "route_b_dependency_audit"})
EXTERNAL_GATES = {
    "G7": "Independent review",
    "G8": "Workbench numerical parity",
    "G9": "Empirical validation",
}
TRUSTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def new_report(offline, bootstrap):
    return {
        "schema_version": 1,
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
    alpha_exec = checks.get("fine_structure_dependency_audit", "NOT_RUN")
    route_b_exec = checks.get("route_b_dependency_audit", "NOT_RUN")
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
        "physical_closure": "UNRESOLVED",
    }
    gates.update({gate: {"status": "NOT_RUN", "description": text}
                  for gate, text in EXTERNAL_GATES.items()})
    applicable = [checks[name] for name in CHECKS if name != "cache_bootstrap"
                  or report["mode"]["bootstrap"]]
    return gates, gate_status(applicable)


def validate_report(report):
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
    proof_status = gate_status([checks[name] for gate in ("G2", "G3", "G4")
                                for name in AUTOMATED_CHECKS[gate]])
    for theorem in report["theorems"]:
        status = proof_status if theorem["formal_proof_status"] == "VERIFIED" else "NOT_RUN"
        if theorem.get("formal_verification_execution") != status or theorem["empirical_status"] != "NOT_RUN":
            raise ValueError(f"Invalid certification claim for {theorem['id']}")
    if checks["axiom_and_placeholder_audit"] == "PASS":
        declarations = [d for theorem in report["theorems"] for d in theorem["declarations"]]
        if not declarations or any(not isinstance(d["axioms"], list)
                                   or not set(d["axioms"]) <= TRUSTED_AXIOMS for d in declarations):
            raise ValueError("Completed axiom audit requires authorized declaration dependencies")


def write_report(path, report):
    report["gates"], report["execution_status"] = claims(report)
    checks = report["checks"]
    proof_status = gate_status([checks[name] for gate in ("G2", "G3", "G4")
                                for name in AUTOMATED_CHECKS[gate]])
    for theorem in report["theorems"]:
        theorem["formal_verification_execution"] = (
            proof_status if theorem["formal_proof_status"] == "VERIFIED" else "NOT_RUN"
        )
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
