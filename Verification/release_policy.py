"""Version-dependent release qualification policy."""

import json
from pathlib import Path


POLICY_FILES = {
    "v0.3": "Integration/ReleasePolicies/v0.3.x.json",
    "v0.4": "Integration/ReleasePolicies/v0.4.0.json",
}


def load_policy(files, release):
    family = ".".join(release.split(".")[:2])
    path = POLICY_FILES.get(family)
    if path is None or path not in files:
        raise ValueError(f"No release qualification policy for {release}")
    policy = json.loads(files[path])
    if policy["series"] != family:
        raise ValueError(f"Release policy identity differs for {release}")
    return policy


def qualification(policy, executions, checks):
    obligations = {}
    blockers = []
    for key, definition in policy["obligations"].items():
        status = executions.get(key, "NOT_RUN")
        if status not in {"PASS", "FAIL", "NOT_RUN", "TARGET_DEPENDENT", "UNRESOLVED"}:
            raise ValueError(f"Invalid execution status for {key}: {status}")
        requirement = definition["release_requirement"]
        applicable = definition["applicability"] == "APPLICABLE"
        row = {
            "execution_status": status,
            "release_requirement": requirement,
            "applicability": definition["applicability"],
            "deferred_target_version": definition["deferred_target_version"],
        }
        obligations[key] = row
        if requirement == "REQUIRED" and applicable and status != "PASS":
            blockers.append(key)
    for check in policy["mandatory_release_checks"]:
        if checks.get(check) != "PASS":
            blockers.append(f"CHECK:{check}")
    return {
        "release_class": policy["release_class"],
        "obligations": obligations,
        "blockers": sorted(blockers),
        "formal_release_qualified": not blockers,
    }


def verify_obligation_statuses(obligations, policy):
    if obligations.keys() != policy["obligations"].keys():
        raise ValueError("Acceptance obligation inventory differs from the version policy")
    for key, definition in policy["obligations"].items():
        row = obligations[key]
        if any(row[field] != definition[field] for field in
               ("release_requirement", "applicability", "deferred_target_version")):
            raise ValueError(f"Release qualification policy differs for {key}")
        if row["release_requirement"] == "REQUIRED" and row["execution_status"] != "PASS":
            raise ValueError(f"Required release obligation did not pass: {key}")
        if row["execution_status"] not in {"PASS", "FAIL", "NOT_RUN", "TARGET_DEPENDENT", "UNRESOLVED"}:
            raise ValueError(f"Invalid execution status for {key}")
    return True


def verify_release_claims(record, formal_qualified):
    expected_status = "KERNEL_CERTIFIED" if formal_qualified else "NOT_QUALIFIED"
    if (record["FORMAL_RELEASE_QUALIFIED"] is not formal_qualified
            or record["FORMAL_MATHEMATICAL_STATUS"] != expected_status
            or record["SCIENTIFIC_STATUS"] != "EXPLORATORY_NOT_CERTIFIED"
            or record["SCIENTIFIC_RELEASE_QUALIFIED"] is not False
            or record["PHYSICAL_CLOSURE"] != "UNRESOLVED"
            or record["RELEASE_QUALIFIED"] is not False):
        raise ValueError("Formal qualification cannot promote scientific qualification or physical closure")
