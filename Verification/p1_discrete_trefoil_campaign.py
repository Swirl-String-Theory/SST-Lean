#!/usr/bin/env python3
"""P1 CPU reference campaign: discrete trefoil A-fit + BEM M_max/L_cert ledger.

Does not promote N_RT as a physical normalizer. Writes a machine-readable
summary under Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import platform
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT / "Integration"
OUT_NAME = "P1_DiscreteTrefoilCampaign_v0.1.0-outputs"
A_REQ = 1.0 / (4.0 * math.pi)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def sha256_lf_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes().replace(b"\r\n", b"\n"))


def write_json(path: Path, obj: Any) -> None:
    path.write_text(json.dumps(obj, indent=2, sort_keys=False) + "\n", encoding="utf-8")


def freeze_unit_circle(path: Path, n: int = 1024) -> Dict[str, Any]:
    """CCW unit circle in the xy-plane; freeze bytes before any fit."""
    path.parent.mkdir(parents=True, exist_ok=True)
    theta = np.linspace(0.0, 2.0 * math.pi, n, endpoint=False)
    pts = np.column_stack([np.cos(theta), np.sin(theta), np.zeros(n)])
    lines = [f"{x:.17g} {y:.17g} {z:.17g}" for x, y, z in pts]
    text = "\n".join(lines) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")
    return {
        "path": str(path.as_posix()),
        "n": n,
        "orientation": "ccw_xy",
        "sha256": sha256_file(path),
        "notes": "Generated and frozen by P1 campaign; not a historical archive member.",
    }


def load_xyz(path: Path) -> np.ndarray:
    rows: List[List[float]] = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.replace(",", " ").split()
        if len(parts) < 3:
            continue
        try:
            rows.append([float(parts[0]), float(parts[1]), float(parts[2])])
        except ValueError:
            continue
    if len(rows) < 8:
        raise ValueError(f"Too few XYZ points in {path}")
    return np.asarray(rows, dtype=np.float64)


def circular_index_distance(i: int, j: int, n: int) -> int:
    d = abs(i - j)
    return min(d, n - d)


def polyline_geometry(pts: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray, float, float, float]:
    """Closed polyline: unit tangents, arclength weights, length, mesh h, coarse min distance."""
    n = len(pts)
    nxt = np.roll(pts, -1, axis=0)
    seg = nxt - pts
    ds = np.linalg.norm(seg, axis=1)
    if np.any(ds <= 0.0):
        raise ValueError("Degenerate polyline segment")
    tangents = seg / ds[:, None]
    L = float(np.sum(ds))
    h = float(np.mean(ds))
    # Coarse positive pairwise distance excluding near-index neighbors on the circle.
    exclude = max(2, n // 64)
    d_min = float("inf")
    for i in range(n):
        for j in range(i + 1, n):
            if circular_index_distance(i, j, n) < exclude:
                continue
            d = float(np.linalg.norm(pts[j] - pts[i]))
            if 0.0 < d < d_min:
                d_min = d
    if not math.isfinite(d_min):
        d_min = float(np.min(ds))
    return pts, tangents, ds, L, h, d_min


def e_bs_norm_numpy(a: float, pts: np.ndarray, tangents: np.ndarray, ds: np.ndarray, block: int = 256) -> float:
    """v9.3 ordered-pair chord-cutoff kernel (factor 1/(8π))."""
    n = len(pts)
    total = 0.0
    all_idx = np.arange(n)
    for i0 in range(0, n, block):
        i1 = min(i0 + block, n)
        Pi = pts[i0:i1]
        Ti = tangents[i0:i1]
        dsi = ds[i0:i1]
        ii = np.arange(i0, i1)
        row_sum = np.zeros(i1 - i0, dtype=float)
        for j0 in range(0, n, block):
            j1 = min(j0 + block, n)
            Pj = pts[j0:j1]
            Tj = tangents[j0:j1]
            dsj = ds[j0:j1]
            jj = all_idx[j0:j1]
            diff = Pj[None, :, :] - Pi[:, None, :]
            dist = np.linalg.norm(diff, axis=2)
            dot_tt = Ti @ Tj.T
            mask = (dist > a) & (ii[:, None] != jj[None, :])
            contrib = np.where(mask, dot_tt / np.maximum(dist, 1e-300), 0.0)
            row_sum += contrib @ dsj
        total += float(np.sum(row_sum * dsi))
    return float(total / (8.0 * math.pi))


def extract_A_fit(a_scan: np.ndarray, E_vals: np.ndarray, L: float, d_min: float) -> Dict[str, Any]:
    x_scan = -np.log(a_scan)
    y_scan = E_vals / L
    A_local = np.diff(y_scan) / np.diff(x_scan)
    coeffs = np.polyfit(x_scan, y_scan, 1)
    A_global = float(coeffs[0])
    b_global = float(coeffs[1])
    # Discrete chord masks make E piecewise-flat; keep only local slopes where E moved.
    moved = np.abs(np.diff(E_vals)) > 1e-14 * (1.0 + np.max(np.abs(E_vals)))
    usable = np.isfinite(A_local) & moved
    if np.any(usable):
        plateau = A_local[usable]
        A_plateau = float(np.median(plateau))
        A_spread = float(np.std(plateau))
        n_usable = int(np.count_nonzero(usable))
    else:
        A_plateau = A_global
        A_spread = float("nan")
        n_usable = 0
    A_report = A_global  # primary discrete smoke metric
    remainder_proxy = float(np.max(np.abs(y_scan - (A_report * x_scan + b_global))))
    return {
        "A_K": A_report,
        "A_global": A_global,
        "A_plateau_median": A_plateau,
        "A_plateau_std": A_spread,
        "n_local_slopes_used": n_usable,
        "A_req": A_REQ,
        "A_ratio": A_report / A_REQ,
        "A_ratio_plateau": A_plateau / A_REQ if math.isfinite(A_plateau) else float("nan"),
        "A_ratio_global": A_global / A_REQ,
        "remainder_proxy_max_abs": remainder_proxy,
        "L": L,
        "d_min": d_min,
        "n_a": int(len(a_scan)),
        "notes": (
            "Primary A_K is the global log-fit slope on E/L vs -log a. "
            "Remainder proxy is max |E/L - (A_K*(-log a)+b)|; not a certified T023 epsilon."
        ),
    }


def fit_xyz(path: Path, n_a: int = 16) -> Dict[str, Any]:
    """Fit A on a cutoff window above the mesh scale and below self-distance."""
    pts_raw = load_xyz(path)
    pts, tangents, ds, L, h, d_min = polyline_geometry(pts_raw)
    # Continuum log window needs a ≳ few mesh steps; a ≪ d_min keeps local self-contact out.
    a_lo = max(2.0 * h, 1e-9)
    a_hi = min(0.45 * d_min, 0.12 * L)
    if a_hi <= a_lo * 2.0:
        a_hi = min(max(a_lo * 6.0, 12.0 * h), 0.25 * L)
    a_scan = np.logspace(math.log10(a_lo), math.log10(a_hi), n_a)
    t0 = time.perf_counter()
    E_vals = np.array([e_bs_norm_numpy(float(a), pts, tangents, ds) for a in a_scan], dtype=float)
    elapsed = time.perf_counter() - t0
    fit = extract_A_fit(a_scan, E_vals, L, d_min)
    fit["mesh_h"] = h
    fit["a_lo"] = float(a_lo)
    fit["a_hi"] = float(a_hi)
    return {
        "fixture": str(path.as_posix()),
        "sha256": sha256_file(path),
        "n_points": int(len(pts)),
        "backend": "numpy",
        "elapsed_s": elapsed,
        "a_scan": a_scan.tolist(),
        "E_norm": E_vals.tolist(),
        "fit": fit,
        "scientific_status": "REFERENCE_NOT_PROMOTED",
    }


def _read_csv_rows(path: Path) -> List[Dict[str, str]]:
    if not path.is_file():
        return []
    lines = [ln for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if len(lines) < 2:
        return []
    headers = lines[0].split(",")
    return [dict(zip(headers, row.split(","))) for row in lines[1:]]


def run_bem_smoke(workbench: Path, outdir: Path, timeout_s: int) -> Dict[str, Any]:
    """Run BEMv8→v13 smoke with explicit script paths (Workbench versions live in sibling dirs)."""
    bem_root = workbench / "01_research/B_closures/B004_route_b_rt_bem"
    ideal = bem_root / "knot-data/ideal.txt"
    v5 = bem_root / "B004-v5/routeB_RT_bem_v5_soft_hk_falsifier.py"
    v8 = bem_root / "B004-v8/routeB_RT_bem_v8_pair_length_budget.py"
    v13 = bem_root / "B004-v13/routeB_RT_bem_v13_certified_length_budget.py"
    v18 = bem_root / "B004-v18/routeB_RT_bem_v18_multiknot_exponent_test.py"
    missing = [str(p) for p in (ideal, v5, v8, v13) if not p.is_file()]
    if missing:
        return {"status": "MISSING", "missing": missing}

    outdir.mkdir(parents=True, exist_ok=True)
    local_ideal = outdir / "ideal.txt"
    shutil.copy2(ideal, local_ideal)
    v8_dir = outdir / "runs/3_1/bemv8_base"
    v13_dir = outdir / "runs/3_1"
    v8_dir.mkdir(parents=True, exist_ok=True)

    common = [
        "--ideal",
        str(local_ideal),
        "--ideal-xml-knot-ids",
        "0:1:1,3:1:1",
        "--target",
        "3_1",
        "--reference",
        "0_1",
        "--n-center",
        "6",
        "--n-theta",
        "2",
        "--n-sphere",
        "8",
        "--tube-fraction",
        "0.38",
        "--outer-factor",
        "2.0",
        "--length-samples",
        "1000",
        "--pair-fit-min-M",
        "4",
        "--pair-fit-tail-frac",
        "0.75",
        "--subrun-timeout",
        "150",
    ]

    t0 = time.perf_counter()
    cmd_v8 = [
        sys.executable,
        str(v8),
        "--outdir",
        str(v8_dir),
        "--v5-script",
        str(v5),
        *common,
    ]
    proc_v8 = subprocess.run(cmd_v8, cwd=str(v8.parent), capture_output=True, text=True, timeout=timeout_s)
    (outdir / "bem_v8_stdout.txt").write_text(proc_v8.stdout or "", encoding="utf-8")
    (outdir / "bem_v8_stderr.txt").write_text(proc_v8.stderr or "", encoding="utf-8")
    if proc_v8.returncode != 0:
        return {
            "status": "FAIL",
            "stage": "v8",
            "returncode": proc_v8.returncode,
            "elapsed_s": time.perf_counter() - t0,
            "command": cmd_v8,
            "ideal_sha256": sha256_file(ideal),
            "N_RT_promoted": False,
            "scientific_status": "REFERENCE_NOT_PROMOTED",
        }

    cmd_v13 = [
        sys.executable,
        str(v13),
        "--outdir",
        str(v13_dir),
        "--from-bemv8-outdir",
        str(v8_dir),
        "--v8-script",
        str(v8),
        "--preferred-normalizer",
        "M_Lcert2",
        *common,
    ]
    proc_v13 = subprocess.run(cmd_v13, cwd=str(v13.parent), capture_output=True, text=True, timeout=timeout_s)
    (outdir / "bem_v13_stdout.txt").write_text(proc_v13.stdout or "", encoding="utf-8")
    (outdir / "bem_v13_stderr.txt").write_text(proc_v13.stderr or "", encoding="utf-8")

    result: Dict[str, Any] = {
        "status": "FAIL",
        "stage": "v13",
        "returncode": proc_v13.returncode,
        "elapsed_s": time.perf_counter() - t0,
        "command_v8": cmd_v8,
        "command_v13": cmd_v13,
        "ideal_sha256": sha256_file(ideal),
        "N_RT_promoted": False,
        "scientific_status": "REFERENCE_NOT_PROMOTED",
        "target": "3_1",
    }

    # Prefer certified_normalizer_candidates for explicit Mmax / Lcert rows.
    candidates = _read_csv_rows(v13_dir / "certified_normalizer_candidates.csv")
    audit = _read_csv_rows(v13_dir / "certified_length_audit.csv")
    budget = _read_csv_rows(v13_dir / "alpha_component_budget_v13.csv")
    L_cert: Optional[float] = None
    M_max: Optional[float] = None
    for row in candidates:
        name = row.get("normalizer", "")
        try:
            val = float(row.get("denominator", "nan"))
        except ValueError:
            continue
        if name == "Lcert":
            L_cert = val
        elif name == "Mmax":
            M_max = val
    if L_cert is None and audit:
        try:
            L_cert = float(audit[0].get("L_cert_target_database", "nan"))
        except ValueError:
            pass
    if (M_max is None or L_cert is None) and budget:
        for row in budget:
            if row.get("normalizer") == "M_Lcert2":
                try:
                    if L_cert is None:
                        L_cert = float(row.get("L_cert_target", "nan"))
                    den = float(row.get("normalizer_denominator", "nan"))
                    if M_max is None and L_cert and L_cert != 0 and math.isfinite(den):
                        M_max = den / (L_cert * L_cert)
                except ValueError:
                    pass
                break

    result["L_cert"] = L_cert
    result["M_max"] = M_max
    result["v13_outdir"] = str(v13_dir.as_posix())
    if L_cert is not None and M_max is not None and math.isfinite(L_cert) and math.isfinite(M_max):
        result["M_max_L_cert2_diagnostic"] = M_max * L_cert ** 2
        result["notes"] = (
            "M_max*L_cert^2 reported as a certified-geometry diagnostic only; "
            "N_RT is not promoted as a physical normalizer."
        )
        result["status"] = "PASS" if proc_v13.returncode == 0 else "PARTIAL"
    elif proc_v13.returncode == 0:
        result["status"] = "FAIL"
        result["notes"] = "v13 exited 0 but L_cert/M_max could not be parsed"

    if v18.is_file() and result["status"] in ("PASS", "PARTIAL"):
        cmd_v18 = [
            sys.executable,
            str(v18),
            "--ideal",
            str(local_ideal),
            "--targets",
            "3:1:1",
            "--outdir",
            str(outdir),
            "--from-bemv13-outdirs",
            str(v13_dir),
            "--preferred-normalizer",
            "M_Lcert2",
        ]
        proc_v18 = subprocess.run(cmd_v18, cwd=str(v18.parent), capture_output=True, text=True, timeout=min(120, timeout_s))
        (outdir / "bem_v18_stdout.txt").write_text(proc_v18.stdout or "", encoding="utf-8")
        (outdir / "bem_v18_stderr.txt").write_text(proc_v18.stderr or "", encoding="utf-8")
        result["v18_returncode"] = proc_v18.returncode
        result["elapsed_s"] = time.perf_counter() - t0

    return result


def default_fixtures(workbench: Path, fixtures_dir: Path) -> Dict[str, Path]:
    ruban = (
        workbench
        / "01_research/A_falsifiers/A075_hydrodynamische_resonante_invanging"
        / "A075-v0.2.9/inputs/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"
    )
    boocher = (
        workbench
        / "01_research/A_falsifiers/A068_PKLSA_PhaseClock"
        / "A068_PKLSA_PhaseClock_v0.4.4_Framework_v1.0.10_LONG_TUBE_GPU_DIAGNOSTICS"
        / "A004_LIBRARY_PAYLOAD/data/twist_4_1_m2_boocher_uniform_s_polyline_N2400.xyz"
    )
    unit = fixtures_dir / "unit_circle_ccw_xy_N1024.xyz"
    return {
        "unit_circle": unit,
        "ruban_a075": ruban,
        "boocher_4_1": boocher,
        "gilbert_ideal": workbench / "01_research/B_closures/B004_route_b_rt_bem/knot-data/ideal.txt",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--workbench",
        type=Path,
        default=ROOT.parent / "SST-Workbench",
        help="Path to SST-Workbench checkout",
    )
    parser.add_argument(
        "--outdir",
        type=Path,
        default=INTEGRATION / OUT_NAME,
        help="Campaign output directory",
    )
    parser.add_argument("--skip-bem", action="store_true", help="Skip BEM smoke lane")
    parser.add_argument("--bem-timeout", type=int, default=900, help="BEM smoke timeout seconds")
    parser.add_argument("--n-a", type=int, default=12, help="Number of cutoff samples for A-fit")
    args = parser.parse_args()

    workbench = args.workbench.resolve()
    outdir = args.outdir.resolve()
    fixtures_dir = outdir / "fixtures"
    a_fit_dir = outdir / "a_fit"
    bem_dir = outdir / "bem_smoke"
    outdir.mkdir(parents=True, exist_ok=True)
    a_fit_dir.mkdir(parents=True, exist_ok=True)

    started = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    unit_meta = freeze_unit_circle(fixtures_dir / "unit_circle_ccw_xy_N1024.xyz", n=1024)
    fixtures = default_fixtures(workbench, fixtures_dir)

    expected_sha = {
        "ruban_a075": "127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89",
        "boocher_4_1": "31886c83b2aa50648d56a0339b2eed4342a82b46f726b835ff408ff5ee886094",
        "gilbert_ideal": "66404ee9356501a2441a29c399c36269f83172107f3b405ce802c4d5963b1dbf",
    }

    fixture_ledger: Dict[str, Any] = {
        "unit_circle": unit_meta,
    }
    for key in ("ruban_a075", "boocher_4_1", "gilbert_ideal"):
        path = fixtures[key]
        if not path.is_file():
            fixture_ledger[key] = {"path": str(path), "status": "MISSING"}
            continue
        digest = sha256_file(path)
        fixture_ledger[key] = {
            "path": str(path.as_posix()),
            "sha256": digest,
            "expected_sha256": expected_sha[key],
            "sha_match": digest == expected_sha[key],
            "status": "FROZEN" if digest == expected_sha[key] else "SHA_MISMATCH",
        }

    # Optional mirror control of Ruban: freeze reflected bytes, do not fit unless requested later.
    ruban_path = fixtures["ruban_a075"]
    if ruban_path.is_file():
        ruban = load_xyz(ruban_path)
        mirror = ruban.copy()
        mirror[:, 0] *= -1.0
        mirror_path = fixtures_dir / "RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH_mirror_x.xyz"
        lines = [f"{x:.17g} {y:.17g} {z:.17g}" for x, y, z in mirror]
        mirror_path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
        fixture_ledger["ruban_mirror_x"] = {
            "path": str(mirror_path.as_posix()),
            "sha256": sha256_file(mirror_path),
            "transform": "(x,y,z)->(-x,y,z) point order preserved",
            "status": "FROZEN",
        }

    write_json(outdir / "fixture_ledger.json", fixture_ledger)

    a_fit_results: Dict[str, Any] = {}
    for key in ("unit_circle", "ruban_a075", "boocher_4_1"):
        path = fixtures[key] if key != "unit_circle" else Path(unit_meta["path"])
        if not path.is_file():
            a_fit_results[key] = {"status": "MISSING", "path": str(path)}
            continue
        print(f"[P1] A-fit {key} n={args.n_a} …", flush=True)
        try:
            result = fit_xyz(path, n_a=args.n_a)
            result["status"] = "PASS"
            a_fit_results[key] = result
            write_json(a_fit_dir / f"{key}_a_fit.json", result)
            fit = result["fit"]
            print(
                f"[P1]   A_K={fit['A_K']:.6g} "
                f"ratio={fit['A_ratio']:.4f} vs 1/(4π) "
                f"remainder={fit['remainder_proxy_max_abs']:.3g}",
                flush=True,
            )
        except Exception as exc:  # noqa: BLE001 — campaign must record failures
            a_fit_results[key] = {"status": "FAIL", "path": str(path), "error": str(exc)}
            print(f"[P1]   FAIL {key}: {exc}", flush=True)

    bem_result: Dict[str, Any]
    if args.skip_bem:
        bem_result = {"status": "NOT_RUN", "notes": "Skipped by --skip-bem"}
    else:
        print("[P1] BEM smoke 3:1:1 …", flush=True)
        try:
            bem_result = run_bem_smoke(workbench, bem_dir, timeout_s=args.bem_timeout)
        except subprocess.TimeoutExpired:
            bem_result = {"status": "TIMEOUT", "timeout_s": args.bem_timeout}
        except Exception as exc:  # noqa: BLE001
            bem_result = {"status": "FAIL", "error": str(exc)}
        print(f"[P1]   BEM status={bem_result.get('status')}", flush=True)

    config = {
        "campaign": "P1_cpu_reference",
        "version": "0.1.0",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "host": platform.node(),
        "python": sys.version.split()[0],
        "platform": platform.platform(),
        "workbench": str(workbench.as_posix()),
        "n_a": args.n_a,
        "A_req": A_REQ,
        "backends": {"a_fit": "numpy", "bem": "BEM_V5_SOFT_INDEX_HEAT_KERNEL (via B004-v18 smoke)"},
        "scientific_status": "REFERENCE_NOT_PROMOTED",
        "N_RT_promoted": False,
    }
    config_hash = sha256_bytes(json.dumps(config, sort_keys=True).encode("utf-8"))
    config["config_hash_sha256"] = config_hash

    summary = {
        "schema_version": 1,
        "priority": "P1",
        "config": config,
        "fixtures": fixture_ledger,
        "A_fit": a_fit_results,
        "bem": bem_result,
        "acceptance": {
            "fixture_shas_frozen": bool(
                all(
                    fixture_ledger.get(k, {}).get("status") == "FROZEN"
                    for k in ("ruban_a075", "boocher_4_1", "gilbert_ideal")
                )
                and fixture_ledger.get("unit_circle", {}).get("sha256")
            ),
            "a_fit_executed": all(
                a_fit_results.get(k, {}).get("status") == "PASS"
                for k in ("unit_circle", "ruban_a075", "boocher_4_1")
            ),
            "bem_executed": bem_result.get("status") == "PASS",
            "bem_has_L_cert_M_max": bool(
                bem_result.get("L_cert") is not None and bem_result.get("M_max") is not None
            ),
            "N_RT_not_promoted": True,
        },
        "artifact_paths": {
            "outdir": str(outdir.as_posix()),
            "summary": str((outdir / "summary.json").as_posix()),
            "fixture_ledger": str((outdir / "fixture_ledger.json").as_posix()),
        },
    }
    write_json(outdir / "summary.json", summary)
    write_json(outdir / "run_config.json", config)

    # Zip sibling archive next to Integration/
    zip_base = INTEGRATION / OUT_NAME
    archive = shutil.make_archive(str(zip_base), "zip", root_dir=str(outdir.parent), base_dir=outdir.name)
    summary["artifact_paths"]["zip"] = str(Path(archive).as_posix())
    summary["artifact_paths"]["zip_sha256"] = sha256_file(Path(archive))
    write_json(outdir / "summary.json", summary)

    print(f"[P1] summary={outdir / 'summary.json'}", flush=True)
    print(f"[P1] zip={archive}", flush=True)
    ok = summary["acceptance"]["a_fit_executed"] and (
        args.skip_bem or summary["acceptance"]["bem_executed"]
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
