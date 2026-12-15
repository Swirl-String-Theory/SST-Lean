"""RC6.3 numerical diagnostics for twist adapter, meridian linking, and SL(m)=m-6.

Independent binary64 Gauss / trapezoidal checks. Not a substitute for Lean proofs.
Scientific status: EXPLORATORY_NOT_CERTIFIED.
"""

from __future__ import annotations

import json
import math

import numpy as np


def centerline(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    c2, s2 = np.cos(2 * t), np.sin(2 * t)
    c3, s3 = np.cos(3 * t), np.sin(3 * t)
    r = R0 * (1 + b * c3)
    return np.column_stack((r * c2, r * s2, R0 * b * s3))


def velocity(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    c2, s2 = np.cos(2 * t), np.sin(2 * t)
    c3, s3 = np.cos(3 * t), np.sin(3 * t)
    rp = -3 * R0 * b * s3
    r = R0 * (1 + b * c3)
    return np.column_stack(
        (rp * c2 - 2 * r * s2, rp * s2 + 2 * r * c2, 3 * R0 * b * c3)
    )


def torus_normal(t: np.ndarray) -> np.ndarray:
    """Exact Lean `rubanTorusNormal`: tube-normal (cos 3t·e_r + sin 3t·e_z)."""
    c2, s2 = np.cos(2 * t), np.sin(2 * t)
    c3, s3 = np.cos(3 * t), np.sin(3 * t)
    return np.column_stack((c3 * c2, c3 * s2, s3))


def unit_tangent(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    v = velocity(R0, b, t)
    n = np.linalg.norm(v, axis=1, keepdims=True)
    return v / n


def binormal(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    T = unit_tangent(R0, b, t)
    N = torus_normal(t)
    return np.cross(T, N)


def twisted_normal(R0: float, b: float, m: int, t: np.ndarray) -> np.ndarray:
    chi = m * t
    N = torus_normal(t)
    B = binormal(R0, b, t)
    return np.cos(chi)[:, None] * N + np.sin(chi)[:, None] * B


def twist_density_samples(R0: float, b: float, m: int, n: int) -> np.ndarray:
    """Ribbon-label samples on s in [0,1); T · (N × Nt) / (2π)."""
    s = np.linspace(0.0, 1.0, n, endpoint=False)
    t = 2 * np.pi * s
    # finite-difference normal tangent in s
    h = 1.0 / n
    Np = twisted_normal(R0, b, m, 2 * np.pi * ((s + h) % 1.0))
    Nm = twisted_normal(R0, b, m, 2 * np.pi * ((s - h) % 1.0))
    Nt = (Np - Nm) / (2 * h)
    T = unit_tangent(R0, b, t)
    N = twisted_normal(R0, b, m, t)
    triple = np.einsum("ij,ij->i", T, np.cross(N, Nt))
    return triple / (2 * np.pi)


def integrated_twist(R0: float, b: float, m: int, n: int = 4096) -> float:
    dens = twist_density_samples(R0, b, m, n)
    return float(np.mean(dens))  # parameterMeasure on [0,1]


def safe_radius(R0: float, b: float) -> float:
    return R0 * min(b / 2.0, (1.0 - b) ** 2 / 10.0)


def meridian_curve(R0: float, b: float, eps: float, phi: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    P = np.array([R0 * (1 + b), 0.0, 0.0])
    N0 = np.array([1.0, 0.0, 0.0])
    bn = math.sqrt(4 * (1 + b) ** 2 + 9 * b**2)
    B0 = np.array([0.0, 3 * b / bn, -2 * (1 + b) / bn])
    pos = P + eps * (np.cos(phi)[:, None] * N0 + np.sin(phi)[:, None] * B0)
    tan = eps * (-np.sin(phi)[:, None] * N0 + np.cos(phi)[:, None] * B0)
    return pos, tan


def gauss_link(C: np.ndarray, Ct: np.ndarray, D: np.ndarray, Dt: np.ndarray) -> float:
    """Periodic trapezoidal Gauss linking on equal sample grids."""
    n = C.shape[0]
    total = 0.0
    for start in range(0, n, 64):
        block = slice(start, start + 64)
        delta = C[block, None] - D[None, :]
        cross = np.cross(Ct[block, None], Dt[None, :])
        num = np.einsum("ijk,ijk->ij", delta, cross)
        dist2 = np.einsum("ijk,ijk->ij", delta, delta)
        total += float(np.sum(num / dist2**1.5))
    ds = 2 * np.pi / n
    return total * ds * ds / (4 * np.pi)


def push_off(R0: float, b: float, m: int, eps: float, t: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    C = centerline(R0, b, t)
    N = twisted_normal(R0, b, m, t)
    # tangent of push-off ≈ C' + eps N'
    h = 1e-6
    Np = twisted_normal(R0, b, m, t + h)
    Nm = twisted_normal(R0, b, m, t - h)
    Nt = (Np - Nm) / (2 * h)
    Ct = velocity(R0, b, t)
    return C + eps * N, Ct + eps * Nt


def circle_pair_link(
    c: np.ndarray, r: float, P: np.ndarray, eps: float, n: int, orientation: int
) -> float:
    """Linking of a once-covered planar circle about c against the xz meridian at P."""
    t = np.linspace(0.0, 2 * np.pi, n, endpoint=False)
    C = c + r * np.column_stack((np.cos(t), np.sin(t), np.zeros_like(t)))
    Ct = r * np.column_stack((-np.sin(t), np.cos(t), np.zeros_like(t)))
    phi = np.linspace(0.0, 2 * np.pi, n, endpoint=False)
    # meridian after tilt into xz: cos φ e_x − sin φ e_z (orientation=1)
    M = P + eps * np.column_stack((np.cos(phi), np.zeros_like(phi), -orientation * np.sin(phi)))
    Mt = eps * np.column_stack((-np.sin(phi), np.zeros_like(phi), -orientation * np.cos(phi)))
    return gauss_link(C, Ct, M, Mt)


def run_suite(R0: float = 1.0, b: float = 0.154, n: int = 1024) -> dict:
    safe = safe_radius(R0, b)
    # Prefer mid/large admissible widths for high-|m| SL; tiny widths need huge N.
    widths = [0.35 * safe, 0.6 * safe, 0.85 * safe]
    t = np.linspace(0.0, 2 * np.pi, n, endpoint=False)

    tw0 = integrated_twist(R0, b, 0, n=4096)
    twist_increments = []
    for m in range(-12, 13):
        twm = integrated_twist(R0, b, m, n=4096)
        twist_increments.append(
            {
                "m": m,
                "Tw_m": twm,
                "Tw_m_minus_Tw_0": twm - tw0,
                "abs_err_vs_m": abs((twm - tw0) - m),
            }
        )

    meridian_links = []
    for eps in widths:
        C, Ct = centerline(R0, b, t), velocity(R0, b, t)
        M, Mt = meridian_curve(R0, b, eps, t)
        meridian_links.append({"eps": eps, "Lk_C_M": gauss_link(C, Ct, M, Mt)})

    # circle controls (outer/inner at y=0 meridian orientation)
    P = np.array([R0 * (1 + b), 0.0, 0.0])
    c_plus = np.array([b * R0 / 2, 0.0, 0.0])
    c_minus = np.array([-b * R0 / 2, 0.0, 0.0])
    r_plus = R0 * (1 + b / 2)
    r_minus = R0 * (1 - b / 2)
    eps0 = 0.2 * safe
    outer = circle_pair_link(c_plus, r_plus, P, eps0, n, orientation=1)
    inner = circle_pair_link(c_minus, r_minus, P, eps0, n, orientation=1)

    sl_rows = []
    for eps in widths:
        C, Ct = centerline(R0, b, t), velocity(R0, b, t)
        for m in range(-12, 13):
            Y, Yt = push_off(R0, b, m, eps, t)
            sl = gauss_link(C, Ct, Y, Yt)
            sl_rows.append(
                {
                    "m": m,
                    "eps": eps,
                    "SL": sl,
                    "target": m - 6,
                    "abs_err": abs(sl - (m - 6)),
                }
            )

    # orientation / scale controls on outer circle
    outer_flip = circle_pair_link(c_plus, r_plus, P, eps0, n, orientation=-1)
    outer_scaled = circle_pair_link(2 * c_plus, 2 * r_plus, 2 * P, 2 * eps0, n, orientation=1)

    dens0 = twist_density_samples(R0, b, 0, n=512)
    dens3 = twist_density_samples(R0, b, 3, n=512)
    dens_diff = dens3 - dens0

    return {
        "scope": "binary64 diagnostics for RC6.3 S1.4–S1.6; no numerical error certificate",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "R0": R0,
        "b": b,
        "safeRadius": safe,
        "sample_count_linking": n,
        "native_twist_Tw0": tw0,
        "twist_increments_m_minus12_to_12": twist_increments,
        "max_abs_twist_increment_error": max(r["abs_err_vs_m"] for r in twist_increments),
        "mean_density_diff_m3_minus_m0": float(np.mean(dens_diff)),
        "meridian_linking": meridian_links,
        "inner_circle_linking": inner,
        "outer_circle_linking": outer,
        "outer_circle_reversed_orientation": outer_flip,
        "outer_circle_uniform_scale_2": outer_scaled,
        "self_linking_m_minus12_to_12": sl_rows,
        "max_abs_SL_error": max(r["abs_err"] for r in sl_rows),
        "gates": {
            "twist_increment_near_m": max(r["abs_err_vs_m"] for r in twist_increments) < 0.05,
            "meridian_near_plus_one": all(abs(r["Lk_C_M"] - 1.0) < 0.05 for r in meridian_links),
            "inner_near_zero": abs(inner) < 0.05,
            "outer_near_plus_one": abs(outer - 1.0) < 0.05,
            "SL_near_m_minus_6": max(r["abs_err"] for r in sl_rows) < 0.05,
            "scale_control_stable": abs(outer_scaled - outer) < 0.05,
            "orientation_flips_sign": outer_flip * outer < 0,
        },
    }


def phase_samples(R0: float, b: float, eps: float, n: int, integrate_link: bool) -> dict:
    """Independent CPU quadrature with analytic derivatives of the normal frame."""
    period = 2 * math.pi
    h = period / n
    t = h * np.arange(n)
    C, Ct = centerline(R0, b, t), velocity(R0, b, t)
    speed = np.linalg.norm(Ct, axis=1)
    midpoint_speed = np.linalg.norm(velocity(R0, b, t + h / 2), axis=1)
    increments = h * (speed + 4 * midpoint_speed + np.roll(speed, -1)) / 6
    lengths = np.concatenate(([0.0], np.cumsum(increments)))
    phase_arc, rate_arc = period * lengths[:-1] / lengths[-1], period * speed / lengths[-1]

    c2, s2, c3, s3 = np.cos(2 * t), np.sin(2 * t), np.cos(3 * t), np.sin(3 * t)
    radial = np.column_stack((c2, s2, np.zeros_like(t)))
    azimuthal = np.column_stack((-s2, c2, np.zeros_like(t)))
    r, rp, rpp = R0 * (1 + b * c3), -3 * R0 * b * s3, -9 * R0 * b * c3
    acceleration = (rpp - 4 * r)[:, None] * radial + (4 * rp)[:, None] * azimuthal
    acceleration[:, 2] = -9 * R0 * b * s3
    T = Ct / speed[:, None]
    Tt = (acceleration - np.einsum("ij,ij->i", acceleration, T)[:, None] * T) / speed[:, None]
    N = torus_normal(t)
    Nt = -3 * s3[:, None] * radial + 2 * c3[:, None] * azimuthal
    Nt[:, 2] = 3 * c3
    B = np.cross(T, N)
    Bt = np.cross(Tt, N) + np.cross(T, Nt)
    native = np.einsum("ij,ij->i", T, np.cross(N, Nt))
    rows = {}
    for m in range(-12, 13):
        densities, links = {}, {}
        for label, phase, rate in (
            ("arc", m * phase_arc, m * rate_arc),
            ("angular", m * t, np.full(n, float(m))),
        ):
            c, s = np.cos(phase)[:, None], np.sin(phase)[:, None]
            normal = c * N + s * B
            normal_rate = c * Nt + s * Bt + rate[:, None] * (-s * N + c * B)
            # d/ds contributes 2π, which cancels the 1/(2π) in Ribbon.twistDensity.
            densities[label] = np.einsum("ij,ij->i", T, np.cross(normal, normal_rate))
            if integrate_link:
                links[label] = gauss_link(C, Ct, C + eps * normal, Ct + eps * normal_rate)
        delta = densities["arc"] - densities["angular"]
        rows[m] = {
            "twist_angular": float(densities["angular"].mean()),
            "twist_arc": float(densities["arc"].mean()),
            "max_abs_local_density_difference": float(np.max(np.abs(delta))),
            "rms_local_density_difference": float(np.sqrt(np.mean(delta**2))),
            "max_abs_local_density_rate_residual": float(np.max(np.abs(delta - m * (rate_arc - 1)))),
            "max_abs_arc_native_rate_residual": float(np.max(np.abs(densities["arc"] - native - m * rate_arc))),
            **{f"gauss_{key}": result for key, result in links.items()},
        }
    return {"native_twist": float(native.mean()), "windings": rows}


PHASE_TOLERANCES = {
    "twist": 1e-8, "density_rate": 1e-8, "density_rms_refinement": 1e-6,
    "gauss_refined_exact": 1e-4, "gauss_refined_agreement": 1e-4,
    "gauss_grid_change": 2e-2, "nonzero_local_difference": 1e-3,
}


def phase_gates(rows: list[dict]) -> dict[str, bool]:
    tol = PHASE_TOLERANCES
    return {
        "arc_twist_and_refinement": all(
            max(r["twist_increment_error"], r["twist_grid_change"],
                abs(r["twist_angular"] - r["twist_arc"])) < tol["twist"] for r in rows),
        "local_density_rates_and_refinement": all(
            max(r["max_abs_local_density_rate_residual"], r["max_abs_arc_native_rate_residual"])
            < tol["density_rate"] and r["density_rms_grid_change"] < tol["density_rms_refinement"]
            and (r["m"] == 0 or r["max_abs_local_density_difference"] > tol["nonzero_local_difference"])
            for r in rows),
        "arc_gauss_exact_and_refinement": all(
            max(abs(r["gauss_arc"] - (r["m"] - 6)), abs(r["gauss_angular"] - (r["m"] - 6)))
            < tol["gauss_refined_exact"]
            and abs(r["gauss_arc"] - r["gauss_angular"]) < tol["gauss_refined_agreement"]
            and r["gauss_grid_change"] < tol["gauss_grid_change"] for r in rows),
    }


def phase_comparison(R0: float, b: float, n: int) -> dict:
    eps = 0.6 * safe_radius(R0, b)
    coarse = phase_samples(R0, b, eps, n, True)
    refined = phase_samples(R0, b, eps, 2 * n, True)
    density_check = phase_samples(R0, b, eps, 4 * n, False)
    rows = []
    for m, fine in refined["windings"].items():
        previous = coarse["windings"][m]
        rows.append({"m": m, **fine,
                     "twist_increment_error": max(abs(fine[f"twist_{key}"] - refined["native_twist"] - m)
                                                  for key in ("arc", "angular")),
                     "twist_grid_change": max(abs(fine[f"twist_{key}"] - previous[f"twist_{key}"])
                                              for key in ("arc", "angular")),
                     "gauss_grid_change": max(abs(fine[f"gauss_{key}"] - previous[f"gauss_{key}"])
                                              for key in ("arc", "angular")),
                     "gauss_coarse_angular": previous["gauss_angular"],
                     "gauss_coarse_arc": previous["gauss_arc"],
                     "density_rms_grid_change": abs(fine["rms_local_density_difference"] -
                                                    density_check["windings"][m]["rms_local_density_difference"])})
    return {"width": eps, "gauss_resolutions": [n, 2 * n], "density_resolutions": [n, 2 * n, 4 * n],
            "tolerances": PHASE_TOLERANCES, "native_twist": refined["native_twist"],
            "windings": rows, "gates": phase_gates(rows),
            "method": "Grid doubling for the periodic Gauss sum. Composite midpoint Simpson cumulative arclength. "
                      "Analytic frame derivatives for the pointwise connection check."}


STORY1_AMPLITUDES = (0.150, 0.152, 0.154, 0.156)


def amplitude_coverage_report(R0: float = 1.0, n: int = 1024) -> dict:
    """Supplementary Story 1 coverage over the primary b-window (numerical only).

    Universal Lean endpoints remain independent of this sampling. The historical
    primary report at b=0.154 is unchanged; this block extends diagnostics.
    """
    rows = []
    for b in STORY1_AMPLITUDES:
        suite = run_suite(R0=R0, b=b, n=n)
        comparison = phase_comparison(R0, b, n)
        suite["phase_comparison"] = comparison
        suite["gates"].update(comparison["gates"])
        rows.append(
            {
                "b": b,
                "safeRadius": suite["safeRadius"],
                "widths": [0.35 * suite["safeRadius"], 0.6 * suite["safeRadius"],
                           0.85 * suite["safeRadius"]],
                "m_range": list(range(-12, 13)),
                "max_abs_twist_increment_error": suite["max_abs_twist_increment_error"],
                "max_abs_SL_error": suite["max_abs_SL_error"],
                "phase_gates": comparison["gates"],
                "legacy_gates": {
                    k: suite["gates"][k]
                    for k in (
                        "twist_increment_near_m",
                        "meridian_near_plus_one",
                        "inner_near_zero",
                        "outer_near_plus_one",
                        "SL_near_m_minus_6",
                        "scale_control_stable",
                        "orientation_flips_sign",
                    )
                },
                "pass": all(suite["gates"].values()),
            }
        )
    return {
        "scope": "supplementary Story 1 amplitude coverage; numerical only",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "note": "Lean RC6.3.1 endpoints are universal; this does not reopen proved theorems",
        "amplitudes": list(STORY1_AMPLITUDES),
        "rows": rows,
        "all_pass": all(r["pass"] for r in rows),
    }


def validate_report(report: dict) -> None:
    """Verify coverage and the archived CPU gate outcomes."""
    comparison = report["phase_comparison"]
    rows = comparison["windings"]
    n = report["sample_count_linking"]
    widths = [factor * safe_radius(1.0, 0.154) for factor in (0.35, 0.6, 0.85)]
    legacy_sl = report["self_linking_m_minus12_to_12"]
    legacy_twist = report["twist_increments_m_minus12_to_12"]
    meridians = report["meridian_linking"]
    if (report["backend"] != "reference CPU binary64" or (report["R0"], report["b"], n) != (1.0, 0.154, 1024)
            or report["legacy_tolerance"] != 0.05 or report["legacy_twist_samples"] != 4096
            or comparison["tolerances"] != PHASE_TOLERANCES or comparison["width"] != widths[1]
            or comparison["gauss_resolutions"] != [n, 2 * n] or comparison["density_resolutions"] != [n, 2 * n, 4 * n]
            or [row["m"] for row in rows] != list(range(-12, 13))
            or [row["m"] for row in legacy_twist] != list(range(-12, 13))
            or [(row["eps"], row["m"]) for row in legacy_sl] != [(w, m) for w in widths for m in range(-12, 13)]
            or [row["eps"] for row in meridians] != widths):
        raise ValueError("Ruban Story 1 diagnostic inputs or winding coverage differ from the reference")
    for row in rows:
        if (row["gauss_grid_change"] != max(abs(row[f"gauss_{key}"] - row[f"gauss_coarse_{key}"])
                                           for key in ("arc", "angular"))
                or row["twist_increment_error"] != max(abs(row[f"twist_{key}"] - comparison["native_twist"] - row["m"])
                                                       for key in ("arc", "angular"))):
            raise ValueError("Ruban Story 1 reported differences disagree with the samples")
    new_gates = phase_gates(rows)
    old_gates = {
        "twist_increment_near_m": all(abs(row["Tw_m"] - report["native_twist_Tw0"] - row["m"]) < 0.05
                                      for row in legacy_twist),
        "meridian_near_plus_one": all(abs(row["Lk_C_M"] - 1) < 0.05 for row in meridians),
        "inner_near_zero": abs(report["inner_circle_linking"]) < 0.05,
        "outer_near_plus_one": abs(report["outer_circle_linking"] - 1) < 0.05,
        "SL_near_m_minus_6": all(abs(row["SL"] - (row["m"] - 6)) < 0.05 for row in legacy_sl),
        "scale_control_stable": abs(report["outer_circle_uniform_scale_2"] - report["outer_circle_linking"]) < 0.05,
        "orientation_flips_sign": report["outer_circle_reversed_orientation"] * report["outer_circle_linking"] < 0,
    }
    if comparison["gates"] != new_gates or report["gates"] != old_gates | new_gates or not all(report["gates"].values()):
        raise ValueError("Ruban Story 1 numerical gates did not all pass")
    coverage = report.get("amplitude_coverage")
    if coverage is not None:
        if (coverage.get("amplitudes") != list(STORY1_AMPLITUDES)
                or not coverage.get("all_pass")
                or [row["b"] for row in coverage.get("rows", [])] != list(STORY1_AMPLITUDES)):
            raise ValueError("Ruban Story 1 supplementary amplitude coverage failed")


def main() -> None:
    report = run_suite()
    comparison = phase_comparison(report["R0"], report["b"], report["sample_count_linking"])
    report["phase_comparison"] = comparison
    report["legacy_tolerance"] = 0.05
    report["legacy_twist_samples"] = 4096
    report["backend"] = "reference CPU binary64"
    report["gates"].update(comparison["gates"])
    report["amplitude_coverage"] = amplitude_coverage_report(
        R0=report["R0"], n=report["sample_count_linking"])
    print(json.dumps(report, indent=2, allow_nan=False))
    validate_report(report)


if __name__ == "__main__":
    main()
