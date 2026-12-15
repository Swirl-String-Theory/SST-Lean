"""Unit tests for RC7-P2 normalized equal-arclength phase helpers."""

from __future__ import annotations

import math

import numpy as np

from rc65_ruban_tubular_numerical import (
    ARCLENGTH_PHASE_TOL,
    arclength_phase,
    arclength_phase_deriv_density,
    arclength_phase_period,
    arclength_winding_phase,
    run_arclength_phase_checks,
    run_winding_frame_gate,
    speed_factor,
)


def test_speed_factor_positive():
    t = np.linspace(0.0, 2 * math.pi, 64, endpoint=False)
    sf = speed_factor(0.154, t)
    assert np.all(sf > 0.0)


def test_arclength_phase_endpoints():
    b = 0.154
    assert abs(arclength_phase(b, 0.0)) < 1e-12
    assert abs(arclength_phase(b, 2 * math.pi) - 1.0) < ARCLENGTH_PHASE_TOL["endpoint_increment"]


def test_arclength_phase_period_matches_integral():
    b = 0.152
    den = arclength_phase_period(b)
    th = np.linspace(0.0, 2 * math.pi, 4096, endpoint=True)
    assert abs(den - float(np.trapezoid(speed_factor(b, th), th))) < 1e-12


def test_arclength_winding_increment():
    b = 0.154
    for m in (-12, -1, 0, 1, 7, 12):
        inc = float(arclength_winding_phase(b, m, 2 * math.pi) - arclength_winding_phase(b, m, 0.0))
        assert abs(inc - 2 * math.pi * m) < ARCLENGTH_PHASE_TOL["endpoint_increment"]


def test_arclength_phase_periodic_negative():
    b = 0.154
    rng = np.random.default_rng(0)
    t = 2 * math.pi * (rng.random(32) - 0.4)
    f = arclength_phase(b, t)
    for k in (-2, -1, 1, 2):
        fk = arclength_phase(b, t + k * 2 * math.pi)
        assert np.max(np.abs(fk - (f + k))) < ARCLENGTH_PHASE_TOL["periodic_continuation"]


def test_arclength_phase_deriv_density_fd():
    b = 0.154
    t = np.linspace(0.1, 2 * math.pi - 0.1, 41)
    h = 1e-5
    fd = (arclength_phase(b, t + h) - arclength_phase(b, t - h)) / (2 * h)
    dens = arclength_phase_deriv_density(b, t)
    rel = np.max(np.abs(fd - dens) / np.maximum(dens, 1e-12))
    assert rel < ARCLENGTH_PHASE_TOL["phase_deriv_rel"]


def test_arclength_phase_checks_pass():
    report = run_arclength_phase_checks()
    assert report["pass"], report["checks"]


def test_winding_frame_gate_uses_integral_phase():
    report = run_winding_frame_gate()
    assert "max_arclength_proxy_frame_err" not in report
    assert "max_arclength_frame_err" in report
    assert report["pass"], report
