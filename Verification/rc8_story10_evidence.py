"""Check the reference CPU evidence emitted by the RC8 Story 10 runner."""

from dataclasses import asdict
import math

from rc8_story10_numerical import (
    COARSE, FINE, LIMITS, MEDIUM, PAIR_ORDERS, PROFILE_PAIR_LEVELS, Field, rc7, require,
)


def reference_cases():
    return (
        Field(1., .150, .08, "angular", -12),
        Field(.5, .152, .04, "arclength", 12, 2),
        Field(1., .154, .08, "native", 0),
        Field(2., .156, .18, "arclength", -6, 2),
        Field(1., .154, .08, "angular", 6),
        Field(1., .150, .08, "angular", -12, gamma=-1.),
        Field(1., .150, .08, "angular", -12, gamma=0.),
        Field(.5, .152, .04, "arclength", 12, 2, gamma=2.),
    )


def validate_report(report):
    """Verify recorded RC8 CPU coverage and recalculate checks from reported observations."""
    rc7.validate_report(report["reference_v8"])
    require(report["backend"] == "reference CPU binary64" and
            report["scientific_status"] == "EXPLORATORY_NOT_CERTIFIED" and
            all(report[key] == "NOT_RUN" for key in ("intel_arc_sycl_dd32", "cuda", "cpp")) and
            report["limits"] == LIMITS, "report scope or thresholds differ")
    require(tuple(report["pair_orders"]) == PAIR_ORDERS and
            [tuple(level) for level in report["profile_pair_levels"]] == list(PROFILE_PAIR_LEVELS) and
            [tuple(level) for level in report["spatial_levels"]] == [COARSE, MEDIUM, FINE] and
            report["field_check_orders"] == [5, 8, 11], "refinement schedule differs")
    pair_rows = report["pair_sweep"]
    expected_pairs = [
        asdict(Field(1., b, .08, mode, m))
        for b in rc7.AMPLITUDES
        for mode, windings in (("native", (0,)), ("angular", rc7.WINDINGS), ("arclength", rc7.WINDINGS))
        for m in windings
    ]
    require([row["field"] for row in pair_rows] == expected_pairs, "Gauss pair coverage differs")
    for row in pair_rows:
        values = row["linking"]
        separations = row["sampled_minimum_separation_over_a"]
        require(len(values) == len(separations) == 3 and all(map(math.isfinite, values)) and
                all(math.isfinite(value) and value > 0 for value in separations), "Gauss refinement observations")
        errors = [abs(value - (row["field"]["m"] - 6)) for value in values]
        require(errors[-1] <= LIMITS["gauss_error"] and errors[-1] < errors[0], "Gauss convergence")
    cases = reference_cases()
    spatial = report["spatial_helicity"]
    require([row["field"] for row in spatial] == [asdict(field) for field in cases], "helicity coverage differs")
    for field, row in zip(cases, spatial, strict=True):
        target = field.gamma**2 * (field.m - 6)
        values, pairs = row["values"], row["profile_pair_helicity_values"]
        require(row["target"] == target and len(values) == len(pairs) == 3 and
                all(map(math.isfinite, values + pairs)), "helicity refinement observations")
        scale = max(abs(target), field.gamma**2, 1.)
        tolerance = LIMITS["spatial_scaled_error"] * scale
        errors = [abs(value - target) for value in values]
        pair_errors = [abs(value - target) for value in pairs]
        require(
            (values == pairs == [0., 0., 0.] if field.gamma == 0 else
             errors[-1] < errors[0] and pair_errors[-1] <= pair_errors[0]) and
            max(errors[-1], pair_errors[-1], abs(values[-1] - pairs[-1])) <= tolerance and
            abs(values[-1] - values[-2]) <= LIMITS["spatial_scaled_final_step"] * scale,
            "helicity convergence or agreement differs")
    require(spatial[0]["values"] == spatial[5]["values"], "circulation reversal preserves helicity")
    fields = report["field_checks"]
    require([row["field"] for row in fields] == [asdict(field) for field in cases[:5]], "field coverage differs")
    for row in fields:
        checks, pairings = row["curl_div_stokes"], row["volume_and_strand_pairings"]
        require(len(checks) == len(pairings) == 3, "field refinement observations")
        for key, limit in (("curl_error", "curl_scaled_error"),
                           ("divergence_error", "divergence_scaled_error"),
                           ("stokes_error", "stokes_error")):
            require(0 <= checks[-1][key] <= LIMITS[limit], key)
        volume, strand_value = pairings[-1]
        require(abs(volume - strand_value) / max(1., abs(volume), abs(strand_value)) <=
                LIMITS["strand_current_scaled_error"], "independent strand current")
    far = report["far_field"]
    require(far["orders"] == [5, 7] and far["radii_over_R0"] == [4, 8, 16, 32] and
            len(far["values"]) == 2 and all([len(values) for values in level] == [4, 3] and
                all(math.isfinite(x) and x > 0 for values in level for x in values)
                for level in far["values"]), "far-field observations")
    speeds, shells = far["values"][-1]
    require(min(math.log2(x / y) for x, y in zip(speeds, speeds[1:])) >= LIMITS["minimum_far_decay_exponent"] and
            max(y / x for x, y in zip(shells, shells[1:])) <= LIMITS["maximum_shell_ratio"] and
            max(abs(x - y) / y for before, after in zip(*far["values"]) for x, y in zip(before, after)) <=
            LIMITS["far_order_scaled_change"], "far-field convergence or energy tail")
