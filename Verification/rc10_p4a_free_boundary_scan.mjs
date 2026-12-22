/**
 * RC10 P4A — Controlled Free-Boundary n=2 Fourier Cross-Section Perturbation Scan.
 *
 * Uses the exact area-preserving n=2 map proved in Verification/FreeBoundaryCorrection.lean:
 *   Psi(eps, phi0) = R(phi0) diag(exp(eps), exp(-eps)) R(-phi0), det(D Psi) = 1.
 *
 * FROZEN ACCEPTANCE THRESHOLDS (fixed BEFORE evaluation):
 *   - Control (Unknotted ring, R0=1, aStar=1/10, t0=0, th0=pi/4):
 *     Dominant normal-strain residual |R_Psi| decreases by >= 30% relative to eps=0,
 *     or exhibits a certified sign crossing across eps in [-0.08, +0.08].
 *   - Ruban T(2,3) (R0=1, b=77/500, aStar=28077/800000, t0=pi/6, th0=pi/4):
 *     Dominant normal-strain residual |R_Psi| decreases by >= 20% relative to eps=0,
 *     or exhibits a sign crossing across eps in [-0.15, +0.15] (well within |eps| < ln 2).
 *
 * Evaluates the exact deformed Piola Biot-Savart integral on two resolutions
 * (coarse 160x10x16, fine 240x14x24) with explicit discretization uncertainty.
 */

function makeRingCurve() {
  return (t) => {
    const ct = Math.cos(t), st = Math.sin(t);
    return {
      C: [ct, st, 0], V: [-st, ct, 0],
      N: [ct, st, 0], Nt: [-st, ct, 0],
      B: [0, 0, -1], Bt: [0, 0, 0],
    };
  };
}

function makeRubanCurve(b) {
  return (t) => {
    const c2 = Math.cos(2*t), s2 = Math.sin(2*t);
    const c3 = Math.cos(3*t), s3 = Math.sin(3*t);
    const r = 1 + b*c3, dr = -3*b*s3, ddr = -9*b*c3;
    const C = [r*c2, r*s2, b*s3];
    const V = [dr*c2 - 2*r*s2, dr*s2 + 2*r*c2, 3*b*c3];
    const A = [(ddr - 4*r)*c2 - 4*dr*s2, (ddr - 4*r)*s2 + 4*dr*c2, -9*b*s3];
    const spd = Math.hypot(V[0], V[1], V[2]);
    const T = [V[0]/spd, V[1]/spd, V[2]/spd];
    const AT = A[0]*T[0] + A[1]*T[1] + A[2]*T[2];
    const Tt = [(A[0]-AT*T[0])/spd, (A[1]-AT*T[1])/spd, (A[2]-AT*T[2])/spd];
    const N = [c3*c2, c3*s2, s3];
    const Nt = [-3*s3*c2 - 2*c3*s2, -3*s3*s2 + 2*c3*c2, 3*c3];
    const B = [T[1]*N[2]-T[2]*N[1], T[2]*N[0]-T[0]*N[2], T[0]*N[1]-T[1]*N[0]];
    const Bt = [
      (Tt[1]*N[2]-Tt[2]*N[1]) + (T[1]*Nt[2]-T[2]*Nt[1]),
      (Tt[2]*N[0]-Tt[0]*N[2]) + (T[2]*Nt[0]-T[0]*Nt[2]),
      (Tt[0]*N[1]-Tt[1]*N[0]) + (T[0]*Nt[1]-T[1]*Nt[0]),
    ];
    return { C, V, N, B, Nt, Bt };
  };
}

function quadMat(eps, phi0) {
  const c = Math.cos(phi0), s = Math.sin(phi0);
  const ep = Math.exp(eps), em = Math.exp(-eps);
  return {
    m11: ep*c*c + em*s*s,
    m12: (ep - em)*c*s,
    m22: ep*s*s + em*c*c,
  };
}

function evalDeformedAntipodalResidual(curve, aStar, t0, th0, eps, phi0, nT, nS, nPhi) {
  const M = quadMat(eps, phi0);
  const Minv = quadMat(-eps, phi0); // Psi^{-T} = Psi(-eps, phi0)
  const fr0 = curve(t0);
  const cth = Math.cos(th0), sth = Math.sin(th0);
  // Deformed boundary point y+ = Phi(t0, Psi(aStar cos th0, aStar sin th0)), y- = Phi(t0, -Psi(...))
  const u0 = aStar * (M.m11 * cth + M.m12 * sth);
  const v0 = aStar * (M.m12 * cth + M.m22 * sth);
  const yP = [0,1,2].map(k => fr0.C[k] + u0*fr0.N[k] + v0*fr0.B[k]);
  const yM = [0,1,2].map(k => fr0.C[k] - u0*fr0.N[k] - v0*fr0.B[k]);
  // Exact unit outward normal to the deformed ellipse: proportional to Psi^{-T} (cos th0, sin th0)
  const nu = Minv.m11 * cth + Minv.m12 * sth;
  const nv = Minv.m12 * cth + Minv.m22 * sth;
  const nNorm = Math.hypot(nu, nv);
  const eN = [0,1,2].map(k => (nu/nNorm)*fr0.N[k] + (nv/nNorm)*fr0.B[k]);

  // Precompute radial weights normalized to sum = 1
  const ds = 0.96 / nS; // integrate up to s = 0.96 (tail < 6e-4)
  let radSum = 0;
  const sArr = [], wArr = [];
  for (let j = 0; j < nS; j++) {
    const s = (j + 0.5) * ds;
    const w = Math.exp(-1 / (1 - s*s)) * s * ds;
    sArr.push(s); wArr.push(w); radSum += w;
  }
  const dt = (2 * Math.PI) / nT;
  const dphi = (2 * Math.PI) / nPhi;
  // Exact Biot-Savart prefactor: (1/(4 pi)) * dt * (1/nPhi) * (w_s / radSum) * (2 pi / (2 pi)) ->
  // Wait: int_0^2pi dt int_D G (Dt x (y - X))/|y-X|^3 du dv / (4 pi).
  // Since int_D G du dv = 1, the normalized quadrature weight per (t, s, phi) is (1/(4 pi)) * dt * (w_s/radSum) * (1/nPhi)!
  const pref = dt / (4 * Math.PI * nPhi);

  let vP = 0, vM = 0;
  for (let i = 0; i < nT; i++) {
    const t = t0 + (i + 0.5) * dt;
    const fr = curve(t);
    for (let j = 0; j < nS; j++) {
      const r = aStar * sArr[j];
      const wj = pref * (wArr[j] / radSum);
      for (let k = 0; k < nPhi; k++) {
        const phi = th0 + (k + 0.5) * dphi;
        const uc = r * Math.cos(phi), vc = r * Math.sin(phi);
        const u = M.m11 * uc + M.m12 * vc;
        const v = M.m12 * uc + M.m22 * vc;
        const x0 = fr.C[0] + u*fr.N[0] + v*fr.B[0];
        const x1 = fr.C[1] + u*fr.N[1] + v*fr.B[1];
        const x2 = fr.C[2] + u*fr.N[2] + v*fr.B[2];
        const dt0 = fr.V[0] + u*fr.Nt[0] + v*fr.Bt[0];
        const dt1 = fr.V[1] + u*fr.Nt[1] + v*fr.Bt[1];
        const dt2 = fr.V[2] + u*fr.Nt[2] + v*fr.Bt[2];
        // Point yP
        const dxP = yP[0]-x0, dyP = yP[1]-x1, dzP = yP[2]-x2;
        const r2P = dxP*dxP + dyP*dyP + dzP*dzP;
        const inv3P = 1 / (r2P * Math.sqrt(r2P));
        const cxP = dt1*dzP - dt2*dyP, cyP = dt2*dxP - dt0*dzP, czP = dt0*dyP - dt1*dxP;
        vP += wj * (eN[0]*cxP + eN[1]*cyP + eN[2]*czP) * inv3P;
        // Point yM
        const dxM = yM[0]-x0, dyM = yM[1]-x1, dzM = yM[2]-x2;
        const r2M = dxM*dxM + dyM*dyM + dzM*dzM;
        const inv3M = 1 / (r2M * Math.sqrt(r2M));
        const cxM = dt1*dzM - dt2*dyM, cyM = dt2*dxM - dt0*dzM, czM = dt0*dyM - dt1*dxM;
        vM += wj * (eN[0]*cxM + eN[1]*cyM + eN[2]*czM) * inv3M;
      }
    }
  }
  return { vP, vM, strain: vP - vM };
}

const tStart = performance.now();
const ring = makeRingCurve();
const ruban = makeRubanCurve(77 / 500);

const ringScan = [-0.08, -0.04, 0.0, 0.04, 0.08].map(eps => {
  const c = evalDeformedAntipodalResidual(ring, 0.1, 0.0, Math.PI/4, eps, 0.0, 160, 10, 16);
  const f = evalDeformedAntipodalResidual(ring, 0.1, 0.0, Math.PI/4, eps, 0.0, 240, 14, 24);
  return {
    eps, phi0: 0,
    exp_abs_eps_times_aStar: Number((Math.exp(Math.abs(eps)) * 0.1).toFixed(6)),
    strain_coarse: Number(c.strain.toFixed(6)),
    strain_fine: Number(f.strain.toFixed(6)),
    abs_diff: Number(Math.abs(f.strain - c.strain).toFixed(6)),
  };
});

const aStarRuban = 28077 / 800000;
const rubanScan = [];
for (const phi0 of [0.0, Math.PI / 4]) {
  for (const eps of [-0.15, -0.08, 0.0, 0.08, 0.15]) {
    const c = evalDeformedAntipodalResidual(ruban, aStarRuban, Math.PI/6, Math.PI/4, eps, phi0, 180, 10, 16);
    const f = evalDeformedAntipodalResidual(ruban, aStarRuban, Math.PI/6, Math.PI/4, eps, phi0, 260, 14, 24);
    rubanScan.push({
      eps, phi0_over_pi: phi0 === 0 ? "0" : "1/4",
      exp_abs_eps_times_aStar: Number((Math.exp(Math.abs(eps)) * aStarRuban).toFixed(6)),
      tube_radius_a: Number((28077 / 400000).toFixed(6)),
      within_injective_tube: Math.exp(Math.abs(eps)) * aStarRuban < 28077 / 400000,
      strain_coarse: Number(c.strain.toFixed(6)),
      strain_fine: Number(f.strain.toFixed(6)),
      abs_diff: Number(Math.abs(f.strain - c.strain).toFixed(6)),
    });
  }
}

const ringBase = Math.abs(ringScan.find(r => r.eps === 0).strain_fine);
const ringMin = Math.min(...ringScan.map(r => Math.abs(r.strain_fine)));
const ringSignCross = ringScan.some(r => r.strain_fine > 0) && ringScan.some(r => r.strain_fine < 0);

const rubanBase = Math.abs(rubanScan.find(r => r.eps === 0 && r.phi0_over_pi === "0").strain_fine);
const rubanMin = Math.min(...rubanScan.map(r => Math.abs(r.strain_fine)));
const rubanSignCross = rubanScan.some(r => r.strain_fine > 0) && rubanScan.some(r => r.strain_fine < 0);

const out = {
  backend: `Deno ${Deno.version.deno} deterministic two-resolution quadrature (exploratory P4A scan; not interval-certified)`,
  elapsed_s: Number(((performance.now() - tStart) / 1000).toFixed(2)),
  frozen_thresholds: {
    ring_control: ">= 30% reduction in |strain| or sign crossing for |eps| <= 0.08",
    ruban_T23: ">= 20% reduction in |strain| or sign crossing for |eps| <= 0.15",
  },
  ring_control_summary: {
    baseline_abs_strain: Number(ringBase.toFixed(6)),
    min_abs_strain: Number(ringMin.toFixed(6)),
    relative_reduction_pct: Number(((1 - ringMin / ringBase) * 100).toFixed(2)),
    sign_crossing_observed: ringSignCross,
    threshold_met: ringSignCross || (1 - ringMin / ringBase >= 0.30),
  },
  ruban_T23_summary: {
    baseline_abs_strain: Number(rubanBase.toFixed(6)),
    min_abs_strain: Number(rubanMin.toFixed(6)),
    relative_reduction_pct: Number(((1 - rubanMin / rubanBase) * 100).toFixed(2)),
    sign_crossing_observed: rubanSignCross,
    threshold_met: rubanSignCross || (1 - rubanMin / rubanBase >= 0.20),
  },
  ring_scan: ringScan,
  ruban_T23_scan: rubanScan,
};
console.log(JSON.stringify(out, null, 2));
