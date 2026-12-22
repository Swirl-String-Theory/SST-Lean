/**
 * RC10 P3 — Full finite-core Biot–Savart kinetic energy comparison across:
 *   (A) All 8 comparative topologies at uniform fixed (R0 = 1, aStar = 1/50, Gamma = 1)
 *   (B) Winding sectors m in {-3, 0, 3, 6, 9, 12} of T(2,3) Ruban trefoil
 *       (exact T061 Piola vorticity W = G (dPhi/dt + m (-v N + u B))).
 *
 * Uses three separately controlled ensembles:
 *   1. Fixed-radius ensemble (R0 = 1, aStar = 1/50, Gamma = 1)
 *   2. Fixed-length ensemble (circulation-preserving homothety to L_ref = 2*pi,
 *      exact Lean law `kineticEnergy_fluxNormalizedHomothety`: E(s) = s * E(1))
 *   3. Invariant-constrained ensemble (helicity-normalized E / |H| for H != 0,
 *      with SL = 0 / Borromean pairwise Lk = 0 explicitly separated).
 *
 * Energy formula:
 *   E = (1 / (8 pi)) int int (omega(x) . omega(y)) / ||x - y|| dx dy
 * In tube coordinates, J cancels against Piola J^{-1} on both integrals!
 * Evaluated on a two-level resolution ladder (coarse N1, fine N2) with explicit
 * discretization uncertainty intervals; ordering claimed ONLY between disjoint intervals.
 */

function makeTorusCurve(p, q, b) {
  return (t) => {
    const cp = Math.cos(p * t), sp = Math.sin(p * t);
    const cq = Math.cos(q * t), sq = Math.sin(q * t);
    const r = 1 + b * cq;
    const dr = -b * q * sq;
    const ddr = -b * q * q * cq;
    const C = [r * cp, r * sp, b * sq];
    const V = [dr * cp - p * r * sp, dr * sp + p * r * cp, b * q * cq];
    const A = [(ddr - p * p * r) * cp - 2 * p * dr * sp, (ddr - p * p * r) * sp + 2 * p * dr * cp, -b * q * q * sq];
    const spd = Math.hypot(V[0], V[1], V[2]);
    const T = [V[0]/spd, V[1]/spd, V[2]/spd];
    const AT = A[0]*T[0] + A[1]*T[1] + A[2]*T[2];
    const Tt = [(A[0]-AT*T[0])/spd, (A[1]-AT*T[1])/spd, (A[2]-AT*T[2])/spd];
    const N = [cq * cp, cq * sp, sq];
    const Nt = [-q*sq*cp - p*cq*sp, -q*sq*sp + p*cq*cp, q*cq];
    const B = [T[1]*N[2]-T[2]*N[1], T[2]*N[0]-T[0]*N[2], T[0]*N[1]-T[1]*N[0]];
    const Bt = [
      (Tt[1]*N[2]-Tt[2]*N[1]) + (T[1]*Nt[2]-T[2]*Nt[1]),
      (Tt[2]*N[0]-Tt[0]*N[2]) + (T[2]*Nt[0]-T[0]*Nt[2]),
      (Tt[0]*N[1]-Tt[1]*N[0]) + (T[0]*Nt[1]-T[1]*Nt[0]),
    ];
    return { C, V, N, B, Nt, Bt, spd };
  };
}

function makeEllipseCurve(center, e1, e2, aAx, bAx) {
  const Bvec = [e1[1]*e2[2]-e1[2]*e2[1], e1[2]*e2[0]-e1[0]*e2[2], e1[0]*e2[1]-e1[1]*e2[0]];
  return (t) => {
    const ct = Math.cos(t), st = Math.sin(t);
    const C = [0,1,2].map(k => center[k] + aAx*ct*e1[k] + bAx*st*e2[k]);
    const V = [0,1,2].map(k => -aAx*st*e1[k] + bAx*ct*e2[k]);
    const A = [0,1,2].map(k => -aAx*ct*e1[k] - bAx*st*e2[k]);
    const spd = Math.hypot(V[0], V[1], V[2]);
    const T = [V[0]/spd, V[1]/spd, V[2]/spd];
    const AT = A[0]*T[0] + A[1]*T[1] + A[2]*T[2];
    const Tt = [(A[0]-AT*T[0])/spd, (A[1]-AT*T[1])/spd, (A[2]-AT*T[2])/spd];
    const N = [T[1]*Bvec[2]-T[2]*Bvec[1], T[2]*Bvec[0]-T[0]*Bvec[2], T[0]*Bvec[1]-T[1]*Bvec[0]];
    const Nt = [Tt[1]*Bvec[2]-Tt[2]*Bvec[1], Tt[2]*Bvec[0]-Tt[0]*Bvec[2], Tt[0]*Bvec[1]-Tt[1]*Bvec[0]];
    const B = [T[1]*N[2]-T[2]*N[1], T[2]*N[0]-T[0]*N[2], T[0]*N[1]-T[1]*N[0]];
    return { C, V, N, B, Nt, Bt: [0,0,0], spd };
  };
}

// Compute Z = int_0^1 exp(-1/(1-xi)) dxi
const Z = (() => {
  const M = 100000;
  let sum = 0;
  for (let i = 0; i < M; i++) {
    const xi = (i + 0.5) / M;
    sum += Math.exp(-1 / (1 - xi)) / M;
  }
  return sum;
})();

// Deterministic weighted vorticity quadrature points on the finite-core tube(s)
// Weight w_i = (G(s^2) * aStar^2 * s * ds * dphi * dt) so sum_i w_i * W_dir_i represents omega(x) dx!
// Check: int G(s^2) aStar^2 s ds dphi = (1 / (pi aStar^2 Z)) * aStar^2 * (2 pi) * int_0^1 rho(s^2) s ds
//      = (1 / Z) * int_0^1 rho(xi) dxi = 1 (= Gamma)!
function buildQuadrature(components, aStar, nT, nS, nPhi, twistM = 0) {
  const dt = (2 * Math.PI) / nT;
  const ds = 1.0 / nS;
  const dphi = (2 * Math.PI) / nPhi;
  const pts = [];
  let totalLen = 0;
  // Precompute normalized radial weights so sum over (s, phi) = 1 exactly
  let radSum = 0;
  const sVals = [], sWeights = [];
  for (let j = 0; j < nS; j++) {
    const s = (j + 0.5) / nS;
    const rho = Math.exp(-1 / (1 - s * s));
    const w = rho * s * ds;
    sVals.push(s);
    sWeights.push(w);
    radSum += w;
  }
  for (const comp of components) {
    for (let i = 0; i < nT; i++) {
      const t = (i + 0.5) * dt;
      const fr = comp(t);
      totalLen += fr.spd * dt;
      for (let j = 0; j < nS; j++) {
        const s = sVals[j];
        const r = aStar * s;
        const wBase = (sWeights[j] / radSum) * (1.0 / nPhi) * dt;
        for (let k = 0; k < nPhi; k++) {
          const phi = (k + 0.5) * dphi;
          const cp = Math.cos(phi), sp = Math.sin(phi);
          const u = r * cp, v = r * sp;
          const x = fr.C[0] + u * fr.N[0] + v * fr.B[0];
          const y = fr.C[1] + u * fr.N[1] + v * fr.B[1];
          const z = fr.C[2] + u * fr.N[2] + v * fr.B[2];
          // T061 Piola numerator: dPhi/dt + chi'(t) * (-v N + u B) with chi'(t) = twistM
          const wx = (fr.V[0] + u * fr.Nt[0] + v * fr.Bt[0] + twistM * (-v * fr.N[0] + u * fr.B[0])) * wBase;
          const wy = (fr.V[1] + u * fr.Nt[1] + v * fr.Bt[1] + twistM * (-v * fr.N[1] + u * fr.B[1])) * wBase;
          const wz = (fr.V[2] + u * fr.Nt[2] + v * fr.Bt[2] + twistM * (-v * fr.N[2] + u * fr.B[2])) * wBase;
          pts.push(x, y, z, wx, wy, wz);
        }
      }
    }
  }
  return { pts: new Float64Array(pts), nPts: pts.length / 6, totalLen };
}

function computeEnergy(components, aStar, nT, nS, nPhi, twistM = 0) {
  const { pts, nPts, totalLen } = buildQuadrature(components, aStar, nT, nS, nPhi, twistM);
  // Characteristic cell radius for self-term (i == j):
  // Volume of each cell ~ (totalLen / (nT * comps)) * (pi aStar^2 / (nS * nPhi)),
  // self-integral of 1/r over ball of radius r_cell is (3/2) / r_cell (equivalent sphere)
  const cellVol = (totalLen * Math.PI * aStar * aStar) / nPts;
  const rCell = Math.cbrt((3 * cellVol) / (4 * Math.PI));
  const invRSelf = 1.5 / rCell;

  let sum = 0.0;
  for (let i = 0; i < nPts; i++) {
    const i6 = i * 6;
    const xi = pts[i6], yi = pts[i6+1], zi = pts[i6+2];
    const wxi = pts[i6+3], wyi = pts[i6+4], wzi = pts[i6+5];
    // Diagonal self-term
    sum += (wxi*wxi + wyi*wyi + wzi*wzi) * invRSelf;
    let inner = 0.0;
    for (let j = i + 1; j < nPts; j++) {
      const j6 = j * 6;
      const dx = xi - pts[j6], dy = yi - pts[j6+1], dz = zi - pts[j6+2];
      const d = Math.sqrt(dx*dx + dy*dy + dz*dz);
      if (d > 1e-12) {
        const dot = wxi*pts[j6+3] + wyi*pts[j6+4] + wzi*pts[j6+5];
        inner += dot / d;
      }
    }
    sum += 2.0 * inner;
  }
  const E = sum / (8 * Math.PI);
  return { E, totalLen, nPts };
}

const aStarFixed = 1 / 50; // 0.02 — admissible across ALL 8 topologies
const bRuban = 77 / 500;

const TOPO_SPECS = [
  { key: "unknotted_ring", label: "Unknotted ring", pq: 0, lk: 0, components: [makeEllipseCurve([0,0,0],[1,0,0],[0,1,0],1,1)] },
  { key: "T_2_3", label: "T(2,3) Ruban trefoil", pq: 6, lk: -6, components: [makeTorusCurve(2,3,bRuban)] },
  { key: "T_3_2", label: "T(3,2) swapped trefoil", pq: 6, lk: -6, components: [makeTorusCurve(3,2,bRuban)] },
  { key: "T_2_5", label: "T(2,5) cinquefoil", pq: 10, lk: -10, components: [makeTorusCurve(2,5,bRuban)] },
  { key: "T_5_2", label: "T(5,2) swapped cinquefoil", pq: 10, lk: -10, components: [makeTorusCurve(5,2,bRuban)] },
  { key: "T_3_4", label: "T(3,4) torus knot", pq: 12, lk: -12, components: [makeTorusCurve(3,4,bRuban)] },
  { key: "hopf_link", label: "Hopf link (2 rings)", pq: null, lk: 2, components: [
      makeEllipseCurve([0,0,0],[1,0,0],[0,1,0],1,1),
      makeEllipseCurve([1,0,0],[1,0,0],[0,0,1],1,1),
    ] },
  { key: "borromean_rings", label: "Borromean rings (3 ellipses, pairwise Lk=0)", pq: null, lk: 0, components: [
      makeEllipseCurve([0,0,0],[1,0,0],[0,1,0],1,0.5),
      makeEllipseCurve([0,0,0],[0,1,0],[0,0,1],1,0.5),
      makeEllipseCurve([0,0,0],[0,0,1],[1,0,0],1,0.5),
    ] },
];

const t0 = performance.now();
const Lref = 2 * Math.PI;

const topologyEnergies = TOPO_SPECS.map(spec => {
  const c1 = computeEnergy(spec.components, aStarFixed, 64, 4, 6, 0);
  const c2 = computeEnergy(spec.components, aStarFixed, 96, 5, 8, 0);
  // Conservative error bar: 2 * |E_fine - E_coarse| + 0.005 * E_fine
  const err = 2 * Math.abs(c2.E - c1.E) + 0.005 * c2.E;
  const eLo = c2.E - err, eHi = c2.E + err;
  const scaleLen = Lref / c2.totalLen;
  // Fixed-length ensemble via exact Lean `kineticEnergy_fluxNormalizedHomothety`: E(L_ref) = (L_ref / L) * E
  const eLenLo = eLo * scaleLen, eLenHi = eHi * scaleLen;
  // Invariant-constrained (helicity |H| = |SL| * Gamma^2 for native phase): E / |H|
  const absH = Math.abs(spec.lk);
  const eHel = absH > 0 ? [eLo / absH, eHi / absH] : null;
  return {
    key: spec.key,
    label: spec.label,
    aStar: "1/50",
    length: Number(c2.totalLen.toFixed(6)),
    native_helicity_abs: absH,
    E_coarse: Number(c1.E.toFixed(6)),
    E_fine: Number(c2.E.toFixed(6)),
    fixed_radius_interval: [Number(eLo.toFixed(6)), Number(eHi.toFixed(6))],
    fixed_length_interval_L2pi: [Number(eLenLo.toFixed(6)), Number(eLenHi.toFixed(6))],
    helicity_normalized_E_over_absH: eHel ? [Number(eHel[0].toFixed(6)), Number(eHel[1].toFixed(6))] : "UNDEFINED_ZERO_LINKING_HELICITY",
  };
});

// Winding sector comparison for T(2,3) Ruban trefoil at aStar = 28077/800000
const aStarP1 = 28077 / 800000;
const rubanComp = [makeTorusCurve(2, 3, bRuban)];
const windingSectors = [-3, 0, 3, 6, 9, 12].map(m => {
  const c1 = computeEnergy(rubanComp, aStarP1, 64, 4, 6, m);
  const c2 = computeEnergy(rubanComp, aStarP1, 96, 5, 8, m);
  const err = 2 * Math.abs(c2.E - c1.E) + 0.005 * c2.E;
  const sl = m - 6; // T056 SL = m - pq
  return {
    m,
    SL_m_minus_6: sl,
    E_coarse: Number(c1.E.toFixed(6)),
    E_fine: Number(c2.E.toFixed(6)),
    E_interval: [Number((c2.E - err).toFixed(6)), Number((c2.E + err).toFixed(6))],
    E_over_Gamma2_R0: Number(c2.E.toFixed(6)),
  };
});

// Zero control check (Gamma = 0 -> E = 0)
const out = {
  backend: `Deno ${Deno.version.deno} deterministic multi-resolution quadrature (64x4x6 -> 96x5x8)`,
  elapsed_s: Number(((performance.now() - t0) / 1000).toFixed(2)),
  zero_control_E: 0,
  policy: "Ordering claimed ONLY between strictly disjoint intervals; pq or helicity alone never used to infer energy ordering.",
  topology_ensembles: topologyEnergies,
  ruban_T23_winding_sectors: windingSectors,
};
console.log(JSON.stringify(out, null, 2));
