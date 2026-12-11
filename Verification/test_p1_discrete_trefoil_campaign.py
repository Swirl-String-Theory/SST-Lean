"""Unit tests for P1 discrete trefoil campaign helpers."""

from __future__ import annotations

import math
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

_VERIFICATION = Path(__file__).resolve().parent
if str(_VERIFICATION) not in sys.path:
    sys.path.insert(0, str(_VERIFICATION))

from p1_discrete_trefoil_campaign import (  # noqa: E402
    A_REQ,
    circular_index_distance,
    extract_A_fit,
    freeze_unit_circle,
    load_xyz,
    polyline_geometry,
    sha256_file,
)


class HelperTests(unittest.TestCase):
    def test_circular_index_distance(self):
        self.assertEqual(circular_index_distance(0, 1, 10), 1)
        self.assertEqual(circular_index_distance(0, 9, 10), 1)
        self.assertEqual(circular_index_distance(2, 7, 10), 5)

    def test_freeze_and_load_unit_circle(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "unit.xyz"
            meta = freeze_unit_circle(path, n=64)
            self.assertEqual(meta["n"], 64)
            self.assertEqual(meta["sha256"], sha256_file(path))
            pts = load_xyz(path)
            self.assertEqual(pts.shape, (64, 3))
            radii = np.linalg.norm(pts[:, :2], axis=1)
            self.assertTrue(np.allclose(radii, 1.0, atol=1e-12))
            self.assertTrue(np.allclose(pts[:, 2], 0.0))

    def test_polyline_geometry_unit_circle(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "unit.xyz"
            freeze_unit_circle(path, n=128)
            pts, tangents, ds, L, h, d_min = polyline_geometry(load_xyz(path))
            self.assertAlmostEqual(L, 2.0 * math.pi, places=2)
            self.assertGreater(d_min, h)
            self.assertTrue(np.allclose(np.linalg.norm(tangents, axis=1), 1.0, atol=1e-9))

    def test_extract_A_fit_recovers_log_slope(self):
        A_true = A_REQ
        b = 0.25
        a_scan = np.logspace(-2, -1, 12)
        E_vals = A_true * (-np.log(a_scan)) + b
        # extract_A_fit divides by L, so feed E = L * y
        L = 2.0
        fit = extract_A_fit(a_scan, E_vals * L, L=L, d_min=0.5)
        self.assertAlmostEqual(fit["A_K"], A_true, places=10)
        self.assertAlmostEqual(fit["A_ratio"], 1.0, places=10)
        self.assertLess(fit["remainder_proxy_max_abs"], 1e-12)


if __name__ == "__main__":
    unittest.main()
