/**
 * RC10 P3 — Direct quadratic difference estimator for winding sectors of Ruban T(2,3).
 *
 * Uses the Lean-verified identity in Verification/WindingEnergyBridge.lean:
 *   E(omega_0 + m * omega_1) - E(omega_0) = m * c1 + m^2 * E1
 * where:
 *   c1 = (1 / (4 pi)) int int (omega_0(x) . omega_1(y)) / ||x - y|| dx dy
 *   E1 = (1 / (8 pi)) int int (omega_1(x) . omega_1(y)) / ||x - y|| dx dy > 0.
 *
 * By computing c1 and E1 directly (without subtracting large total self-energies E0),
 * we isolate the O(aStar^2) twist contribution cleanly and determine the continuous
 * minimizer m* = -c1 / (2 E1) for the T053 integer-sector selection theorem
 * `biotSavart_affine_unique_int_minimizer`.
 *
 * Resolution ladder: L1 (64x4x6) -> L2 (96x5x8) -> L3 (128x6x10).
 * Carrier: R0 = 1, b = 77/500, aStar = 28077/800000, Gamma = 1.
 */

function makeRubanCurve(b) {
  return (t) => {
    const c2 = Math.cos(2 * t), s2 = Math.sin(2 * t);
    const c3 = Math.cos(3 * t), s3 = Math.sin(3 * t);
    const r = 1 + b * c3, dr = -3 * b * s3, ddr = -9 * b * c3;
    const C = [r * c2, r * s2, b * s3];
    const V = [dr * c2 - 2 * r * s2, dr * s2 + 2 * r * c2, 3 * b * c3];
    const A = [(ddr - 4 * r) * c2 - 4 * dr * s2, (ddr - 4 * r) * s2 + 4 * dr * c2, -9 * b * s3];
    const spd = Math.hypot(V[0], V[1], V[2]);
    const T = [V[0] / spd, V[1] / spd, V[2] / spd];
    const AT = A[0] * T[0] + A[1] * T[1] + A[2] * T[2];
    const Tt = [(A[0] - AT * T[0]) / spd, (A[1] - AT * T[1]) / spd, (A[2] - AT * T[2]) / spd];
    const N = [c3 * c2, c3 * s2, s3];
    const Nt = [-3 * s3 * c2 - 2 * c3 * s2, -3 * s3 * s2 + 2 * c3 * c2, 3 * c3];
    const B = [T[1] * N[2] - T[2] * N[1], T[2] * N[0] - T[0] * N[2], T[0] * N[1] - T[1] * N[0]];
    const Bt = [
      (Tt[1] * N[2] - Tt[2] * N[1]) + (T[1] * Nt[2] - T[2] * Nt[1]),
      (Tt[2] * N[0] - Tt[0] * N[2]) + (T[2] * Nt[0] - T[0] * Nt[2]),
      (Tt[0] * N[1] - Tt[1] * N[0]) + (T[0] * Nt[1] - T[1] * Nt[0]),
    ];
    return { C, V, N, B, Nt, Bt, spd };
  };
}

function evalCoefficients(aStar, b, nT, nS, nPhi) {
  const curve = makeRubanCurve(b);
  const dt = (2 * Math.PI) / nT;
  const ds = 1.0 / nS;
  const dphi = (2 * Math.PI) / nPhi;

  let radSum = 0;
  const sVals = [], sWeights = [];
  for (let j = 0; j < nS; j++) {
    const s = (j + 0.5) / nS;
    const w = Math.exp(-1 / (1 - s * s)) * s * ds;
    sVals.push(s); sWeights.push(w); radSum += w;
  }

  const nPts = nT * nS * nPhi;
  const pos = new Float64Array(nPts * 3);
  const w0 = new Float64Array(nPts * 3);
  const w1 = new Float64Array(nPts * 3);
  let totalLen = 0;
  let idx = 0;
  for (let i = 0; i < nT; i++) {
    const t = (i + 0.5) * dt;
    const fr = curve(t);
    totalLen += fr.spd * dt;
    for (let j = 0; j < nS; j++) {
      const r = aStar * sVals[j];
      const wBase = (sWeights[j] / radSum) * (1.0 / nPhi) * dt;
      for (let k = 0; k < nPhi; k++) {
        const phi = (k + 0.5) * dphi;
        const u = r * Math.cos(phi), v = r * Math.sin(phi);
        const p3 = idx * 3;
        pos[p3]     = fr.C[0] + u * fr.N[0] + v * fr.B[0];
        pos[p3 + 1] = fr.C[1] + u * fr.N[1] + v * fr.B[1];
        pos[p3 + 2] = fr.C[2] + u * fr.N[2] + v * fr.B[2];
        // Native vorticity omega_0: G * dPhi/dt
        w0[p3]     = (fr.V[0] + u * fr.Nt[0] + v * fr.Bt[0]) * wBase;
        w0[p3 + 1] = (fr.V[1] + u * fr.Nt[1] + v * fr.Bt[1]) * wBase;
        w0[p3 + 2] = (fr.V[2] + u * fr.Nt[2] + v * fr.Bt[2]) * wBase;
        // Unit twist vorticity omega_1: G * (-v N + u B)
        w1[p3]     = (-v * fr.N[0] + u * fr.B[0]) * wBase;
        w1[p3 + 1] = (-v * fr.N[1] + u * fr.B[1]) * wBase;
        w1[p3 + 2] = (-v * fr.N[2] + u * fr.B[2]) * wBase;
        idx++;
      }
    }
  }

  const cellVol = (totalLen * Math.PI * aStar * aStar) / nPts;
  const rCell = Math.cbrt((3 * cellVol) / (4 * Math.PI));
  const invRSelf = 1.5 / rCell;

  let sum01 = 0.0, sum11 = 0.0;
  for (let i = 0; i < nPts; i++) {
    const i3 = i * 3;
    const xi = pos[i3], yi = pos[i3 + 1], zi = pos[i3 + 2];
    const w0x = w0[i3], w0y = w0[i3 + 1], w0z = w0[i3 + 2];
    const w1x = w1[i3], w1y = w1[i3 + 1], w1z = w1[i3 + 2];
    sum01 += (w0x * w1x + w0y * w1y + w0z * w1z) * invRSelf;
    sum11 += (w1x * w1x + w1y * w1y + w1z * w1z) * invRSelf;
    let in01 = 0.0, in11 = 0.0;
    for (let j = i + 1; j < nPts; j++) {
      const j3 = j * 3;
      const dx = xi - pos[j3], dy = yi - pos[j3 + 1], dz = zi - pos[j3 + 2];
      const invD = 1.0 / Math.sqrt(dx * dx + dy * dy + dz * dz);
      // Symmetric cross term: w0_i . w1_j + w1_i . w0_j
      in01 += (w0x * w1[j3] + w0y * w1[j3 + 1] + w0z * w1[j3 + 2] +
               w1x * w0[j3] + w1y * w0[j3 + 1] + w1z * w0[j3 + 2]) * invD;
      in11 += (w1x * w1[j3] + w1y * w1[j3 + 1] + w1z * w1[j3 + 2]) * invD;
    }
    sum01 += in01; // already summed both (i,j) and (j,i)
    sum11 += 2.0 * in11;
  }
  const c1 = sum01 / (4 * Math.PI);
  const E1 = sum11 / (8 * Math.PI);
  const mStar = -c1 / (2 * E1);
  return { nT, nS, nPhi, nPts, c1, E1, mStar };
}

const t0 = performance.now();
const aStar = 28077 / 800000;
const b = 77 / 500;
const L1 = evalCoefficients(aStar, b, 64, 4, 6);
const L2 = evalCoefficients(aStar, b, 96, 5, 8);
const L3 = evalCoefficients(aStar, b, 128, 6, 10);

const c1Err = 2 * Math.abs(L3.c1 - L2.c1) + 0.005 * Math.abs(L3.c1);
const E1Err = 2 * Math.abs(L3.E1 - L2.E1) + 0.005 * Math.abs(L3.E1);
const c1Iv = [L3.c1 - c1Err, L3.c1 + c1Err];
const E1Iv = [L3.E1 - E1Err, L3.E1 + E1Err];
const mStarLo = Math.min(-c1Iv[1] / (2 * E1Iv[0]), -c1Iv[1] / (2 * E1Iv[1]), -c1Iv[0] / (2 * E1Iv[0]), -c1Iv[0] / (2 * E1Iv[1]));
const mStarHi = Math.max(-c1Iv[1] / (2 * E1Iv[0]), -c1Iv[1] / (2 * E1Iv[1]), -c1Iv[0] / (2 * E1Iv[0]), -c1Iv[0] / (2 * E1Iv[1]));

const sectors = [0, 3, 4, 5, 6, 7, 8, 9].map(m => {
  const lo = Math.min(m * c1Iv[0], m * c1Iv[1]) + m * m * E1Iv[0];
  const hi = Math.max(m * c1Iv[0], m * c1Iv[1]) + m * m * E1Iv[1];
  return { m, SL: m - 6, dE_mid: Number((m * L3.c1 + m * m * L3.E1).toFixed(8)), dE_interval: [Number(lo.toFixed(8)), Number(hi.toFixed(8))] };
});

const out = {
  backend: `Deno ${Deno.version.deno} direct quadratic-difference quadrature (L1=64x4x6, L2=96x5x8, L3=128x6x10)`,
  elapsed_s: Number(((performance.now() - t0) / 1000).toFixed(2)),
  carrier: { R0: "1", b: "77/500", aStar: "28077/800000", Gamma: "1" },
  ladder: [L1, L2, L3],
  c1_interval: c1Iv,
  E1_interval: E1Iv,
  mStar_midpoint: Number(L3.mStar.toFixed(6)),
  mStar_interval: [Number(mStarLo.toFixed(6)), Number(mStarHi.toFixed(6))],
  unique_int_minimizer_T053: Math.round(L3.mStar),
  mStar_separated_from_half_integers: Math.floor(mStarLo + 0.5) === Math.floor(mStarHi + 0.5),
  sectors_dE_from_m0: sectors,
};
console.log(JSON.stringify(out, null, 2));
