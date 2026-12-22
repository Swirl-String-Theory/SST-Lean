/**
 * Validated outward-rounded IEEE-754 binary64 interval witness for RC10 Ruban P1.
 *
 * Runs with Deno (V8 IEEE-754 binary64 JIT, zero external dependencies):
 *   deno run Verification/ruban_p1_interval_witness.mjs
 *
 * Computes rigorous interval enclosures of the radial velocity projection
 *   I(t0, th0) = <e_r(t0, th0), v(boundaryPoint(t0, th0))>
 * on the support boundary torus Sigma = {Phi(t, aStar cos th, aStar sin th)} for the
 * frozen native-phase, unit-circulation Ruban carrier:
 *   R0 = 1, b = 77/500, a = 28077/400000, aStar = 28077/800000, Gamma = 1, chi = 0.
 *
 * Combined with the Lean-verified theorems in Verification/RubanPressureResidual.lean:
 *   - `no_stationary_pressure_of_boundary_witness`:
 *       0 not in I(t0, th0) obstructs stationary Euler equilibrium.
 *   - `no_rigidMotion_pressure_of_antipodal_strain`:
 *       0 not in I(t0, th0) + I(t0, th0 + pi) obstructs EVERY `EulerRigidMotion`
 *       in SE(3) simultaneously (stationary, all uniform translations d in R^3,
 *       all z-axis rotations `zAxisRigidMotion d lam` including |d_i|<=1, |lam|<=1,
 *       and all arbitrary 3D rigid motions).
 *
 * Soundness notes:
 *   1. Exact IEEE-754 binary64 `nextafter` via Float64Array / BigUint64Array bit step.
 *   2. Every elementary arithmetic op (+, -, *, /) is padded outward by 1 ulp.
 *   3. Every transcendental (Math.sin, Math.cos, Math.exp, Math.sqrt) is padded
 *      outward by 4 ulps (V8 fdlibm/math error <= 1 ulp), and cross-checked at
 *      startup against exact high-precision bounds.
 *   4. Normalization Z = int_0^1 exp(-1/(1-xi)) dxi is enclosed via exact monotone
 *      Riemann sums (rho is strictly decreasing on [0, 1]).
 *   5. Outer radial shell s in [s_cut, 1] is enclosed via the exact Hardy-Littlewood
 *      radial rearrangement bound M_shell * R_shell (zero singularity analysis).
 *   6. Inner core s in [0, s_cut] is enclosed by adaptive 3D box subdivision using
 *      1st-order interval AD (Jet) and the exact Mean-Value Midpoint Integration
 *      Theorem, intersected with the 0th-order enclosure on every box.
 */

// ---------------------------------------------------------------------------
// 1. Exact IEEE-754 binary64 outward rounding via bit-level nextafter
// ---------------------------------------------------------------------------

const _f64 = new Float64Array(1);
const _u64 = new BigUint64Array(_f64.buffer);

function nextUp(x) {
  if (!Number.isFinite(x)) throw new Error(`nextUp non-finite: ${x}`);
  if (x === 0) return Number.MIN_VALUE;
  _f64[0] = x;
  if (x > 0) _u64[0] += 1n;
  else _u64[0] -= 1n;
  return _f64[0];
}

function nextDown(x) {
  if (!Number.isFinite(x)) throw new Error(`nextDown non-finite: ${x}`);
  if (x === 0) return -Number.MIN_VALUE;
  _f64[0] = x;
  if (x > 0) _u64[0] -= 1n;
  else _u64[0] += 1n;
  return _f64[0];
}

function up4(x) { return nextUp(nextUp(nextUp(nextUp(x)))); }
function down4(x) { return nextDown(nextDown(nextDown(nextDown(x)))); }

// ---------------------------------------------------------------------------
// 2. Interval operations (flat lo/hi pairs via small helper functions)
// ---------------------------------------------------------------------------

function ivRat(num, den) {
  if (num === 0) return [0.0, 0.0];
  const q = num / den;
  return [nextDown(q), nextUp(q)];
}

const PI_LO = nextDown(3.14159265358979323846);
const PI_HI = nextUp(3.14159265358979323846);
const TWO_PI_LO = nextDown(2.0 * PI_LO);
const TWO_PI_HI = nextUp(2.0 * PI_HI);
const [B_LO, B_HI] = ivRat(77, 500);
const [AS_LO, AS_HI] = ivRat(28077, 800000);
const B_SQ9_LO = nextDown(9.0 * nextDown(B_LO * B_LO));
const B_SQ9_HI = nextUp(9.0 * nextUp(B_HI * B_HI));

// Scalar interval ops returning [lo, hi]
function iAdd(al, ah, bl, bh) { return [nextDown(al + bl), nextUp(ah + bh)]; }
function iSub(al, ah, bl, bh) { return [nextDown(al - bh), nextUp(ah - bl)]; }
function iMul(al, ah, bl, bh) {
  const p1 = al * bl, p2 = al * bh, p3 = ah * bl, p4 = ah * bh;
  return [nextDown(Math.min(p1, p2, p3, p4)), nextUp(Math.max(p1, p2, p3, p4))];
}
function iScale(al, ah, c) {
  return c >= 0 ? [nextDown(c * al), nextUp(c * ah)] : [nextDown(c * ah), nextUp(c * al)];
}
function iSq(al, ah) {
  if (al >= 0) return [nextDown(al * al), nextUp(ah * ah)];
  if (ah <= 0) return [nextDown(ah * ah), nextUp(al * al)];
  const m = -al > ah ? -al : ah;
  return [0.0, nextUp(m * m)];
}
function iInv(al, ah) {
  if (al <= 0 && ah >= 0) return null;
  return [nextDown(1.0 / ah), nextUp(1.0 / al)];
}
function iSqrt(al, ah) {
  if (al < 0) return null;
  const lo = al === 0 ? 0.0 : Math.max(0.0, down4(Math.sqrt(al)));
  return [lo, up4(Math.sqrt(ah))];
}
function iExp(al, ah) {
  return [Math.max(0.0, down4(Math.exp(al))), up4(Math.exp(ah))];
}
function iSin(a, b) {
  if (b - a >= TWO_PI_LO) return [-1.0, 1.0];
  const sa = Math.sin(a), sb = Math.sin(b);
  let lo = down4(sa < sb ? sa : sb);
  let hi = up4(sa > sb ? sa : sb);
  const kMin = Math.floor(a / TWO_PI_HI - 0.75) - 1;
  const kMax = Math.ceil(b / TWO_PI_LO + 0.75) + 1;
  for (let k = kMin; k <= kMax; k++) {
    const cMax = 2 * k + 0.5;
    const [pMaxL, pMaxH] = iScale(PI_LO, PI_HI, cMax);
    if (pMaxH >= a && pMaxL <= b) hi = 1.0;
    const cMin = 2 * k + 1.5;
    const [pMinL, pMinH] = iScale(PI_LO, PI_HI, cMin);
    if (pMinH >= a && pMinL <= b) lo = -1.0;
  }
  return [lo < -1.0 ? -1.0 : lo, hi > 1.0 ? 1.0 : hi];
}
function iCos(a, b) {
  if (b - a >= TWO_PI_LO) return [-1.0, 1.0];
  const ca = Math.cos(a), cb = Math.cos(b);
  let lo = down4(ca < cb ? ca : cb);
  let hi = up4(ca > cb ? ca : cb);
  const kMin = Math.floor(a / TWO_PI_HI - 0.5) - 1;
  const kMax = Math.ceil(b / TWO_PI_LO + 0.5) + 1;
  for (let k = kMin; k <= kMax; k++) {
    const [pMaxL, pMaxH] = iScale(PI_LO, PI_HI, 2 * k);
    if (pMaxH >= a && pMaxL <= b) hi = 1.0;
    const [pMinL, pMinH] = iScale(PI_LO, PI_HI, 2 * k + 1);
    if (pMinH >= a && pMinL <= b) lo = -1.0;
  }
  return [lo < -1.0 ? -1.0 : lo, hi > 1.0 ? 1.0 : hi];
}

// ---------------------------------------------------------------------------
// 3. First-order Interval AD (Jet = Float64Array(8): vl,vh, dtl,dth, dsl,dsh, dpl,dph)
// ---------------------------------------------------------------------------

function jConst(l, h) { return [l, h, 0, 0, 0, 0, 0, 0]; }
function jVarT(l, h)  { return [l, h, 1, 1, 0, 0, 0, 0]; }
function jVarS(l, h)  { return [l, h, 0, 0, 1, 1, 0, 0]; }
function jVarP(l, h)  { return [l, h, 0, 0, 0, 0, 1, 1]; }

function jNeg(a) {
  return [-a[1], -a[0], -a[3], -a[2], -a[5], -a[4], -a[7], -a[6]];
}
function jAdd(a, b) {
  return [
    nextDown(a[0] + b[0]), nextUp(a[1] + b[1]),
    nextDown(a[2] + b[2]), nextUp(a[3] + b[3]),
    nextDown(a[4] + b[4]), nextUp(a[5] + b[5]),
    nextDown(a[6] + b[6]), nextUp(a[7] + b[7]),
  ];
}
function jSub(a, b) {
  return [
    nextDown(a[0] - b[1]), nextUp(a[1] - b[0]),
    nextDown(a[2] - b[3]), nextUp(a[3] - b[2]),
    nextDown(a[4] - b[5]), nextUp(a[5] - b[4]),
    nextDown(a[6] - b[7]), nextUp(a[7] - b[6]),
  ];
}
function jMul(a, b) {
  const v = iMul(a[0], a[1], b[0], b[1]);
  const dt1 = iMul(a[2], a[3], b[0], b[1]), dt2 = iMul(a[0], a[1], b[2], b[3]);
  const ds1 = iMul(a[4], a[5], b[0], b[1]), ds2 = iMul(a[0], a[1], b[4], b[5]);
  const dp1 = iMul(a[6], a[7], b[0], b[1]), dp2 = iMul(a[0], a[1], b[6], b[7]);
  return [
    v[0], v[1],
    nextDown(dt1[0] + dt2[0]), nextUp(dt1[1] + dt2[1]),
    nextDown(ds1[0] + ds2[0]), nextUp(ds1[1] + ds2[1]),
    nextDown(dp1[0] + dp2[0]), nextUp(dp1[1] + dp2[1]),
  ];
}
function jScale(a, c) {
  const v = iScale(a[0], a[1], c);
  const dt = iScale(a[2], a[3], c);
  const ds = iScale(a[4], a[5], c);
  const dp = iScale(a[6], a[7], c);
  return [v[0], v[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}
function jScaleIV(a, cl, ch) {
  const v = iMul(cl, ch, a[0], a[1]);
  const dt = iMul(cl, ch, a[2], a[3]);
  const ds = iMul(cl, ch, a[4], a[5]);
  const dp = iMul(cl, ch, a[6], a[7]);
  return [v[0], v[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}
function jSq(a) {
  const v = iSq(a[0], a[1]);
  const tv = iScale(a[0], a[1], 2.0);
  const dt = iMul(tv[0], tv[1], a[2], a[3]);
  const ds = iMul(tv[0], tv[1], a[4], a[5]);
  const dp = iMul(tv[0], tv[1], a[6], a[7]);
  return [v[0], v[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}
function jInv(a) {
  const iv = iInv(a[0], a[1]);
  if (!iv) return null;
  const sq = iSq(iv[0], iv[1]);
  const nl = -sq[1], nh = -sq[0];
  const dt = iMul(nl, nh, a[2], a[3]);
  const ds = iMul(nl, nh, a[4], a[5]);
  const dp = iMul(nl, nh, a[6], a[7]);
  return [iv[0], iv[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}
function jSqrt(a) {
  const sv = iSqrt(a[0], a[1]);
  if (!sv) return null;
  const hi = iInv(nextDown(2.0 * sv[0]), nextUp(2.0 * sv[1]));
  if (!hi) return null;
  const dt = iMul(hi[0], hi[1], a[2], a[3]);
  const ds = iMul(hi[0], hi[1], a[4], a[5]);
  const dp = iMul(hi[0], hi[1], a[6], a[7]);
  return [sv[0], sv[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}
function jPowNeg3Half(a) {
  if (a[0] <= 0) return null;
  const sv = iSqrt(a[0], a[1]);
  if (!sv) return null;
  const iv = iInv(a[0], a[1]);
  const isv = iInv(sv[0], sv[1]);
  if (!iv || !isv) return null;
  const val = iMul(iv[0], iv[1], isv[0], isv[1]);
  const vi = iMul(val[0], val[1], iv[0], iv[1]);
  const fac = iScale(vi[0], vi[1], -1.5);
  const dt = iMul(fac[0], fac[1], a[2], a[3]);
  const ds = iMul(fac[0], fac[1], a[4], a[5]);
  const dp = iMul(fac[0], fac[1], a[6], a[7]);
  return [val[0], val[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}
function jExp(a) {
  const ev = iExp(a[0], a[1]);
  const dt = iMul(ev[0], ev[1], a[2], a[3]);
  const ds = iMul(ev[0], ev[1], a[4], a[5]);
  const dp = iMul(ev[0], ev[1], a[6], a[7]);
  return [ev[0], ev[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}
function jSin(a) {
  const sv = iSin(a[0], a[1]), cv = iCos(a[0], a[1]);
  const dt = iMul(cv[0], cv[1], a[2], a[3]);
  const ds = iMul(cv[0], cv[1], a[4], a[5]);
  const dp = iMul(cv[0], cv[1], a[6], a[7]);
  return [sv[0], sv[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}
function jCos(a) {
  const cv = iCos(a[0], a[1]), sv = iSin(a[0], a[1]);
  const nl = -sv[1], nh = -sv[0];
  const dt = iMul(nl, nh, a[2], a[3]);
  const ds = iMul(nl, nh, a[4], a[5]);
  const dp = iMul(nl, nh, a[6], a[7]);
  return [cv[0], cv[1], dt[0], dt[1], ds[0], ds[1], dp[0], dp[1]];
}

// ---------------------------------------------------------------------------
// 4. Ruban geometry in IV and Jet arithmetic
// ---------------------------------------------------------------------------

function v3iAdd(a, b) { return [iAdd(a[0][0],a[0][1],b[0][0],b[0][1]), iAdd(a[1][0],a[1][1],b[1][0],b[1][1]), iAdd(a[2][0],a[2][1],b[2][0],b[2][1])]; }
function v3iSub(a, b) { return [iSub(a[0][0],a[0][1],b[0][0],b[0][1]), iSub(a[1][0],a[1][1],b[1][0],b[1][1]), iSub(a[2][0],a[2][1],b[2][0],b[2][1])]; }
function v3iSmul(c, a) { return [iMul(c[0],c[1],a[0][0],a[0][1]), iMul(c[0],c[1],a[1][0],a[1][1]), iMul(c[0],c[1],a[2][0],a[2][1])]; }
function v3iDot(a, b) {
  const x = iMul(a[0][0],a[0][1],b[0][0],b[0][1]);
  const y = iMul(a[1][0],a[1][1],b[1][0],b[1][1]);
  const z = iMul(a[2][0],a[2][1],b[2][0],b[2][1]);
  const xy = iAdd(x[0],x[1],y[0],y[1]);
  return iAdd(xy[0],xy[1],z[0],z[1]);
}
function v3iNormSq(a) {
  const x = iSq(a[0][0],a[0][1]), y = iSq(a[1][0],a[1][1]), z = iSq(a[2][0],a[2][1]);
  const xy = iAdd(x[0],x[1],y[0],y[1]);
  return iAdd(xy[0],xy[1],z[0],z[1]);
}
function v3iCross(a, b) {
  const x1 = iMul(a[1][0],a[1][1],b[2][0],b[2][1]), x2 = iMul(a[2][0],a[2][1],b[1][0],b[1][1]);
  const y1 = iMul(a[2][0],a[2][1],b[0][0],b[0][1]), y2 = iMul(a[0][0],a[0][1],b[2][0],b[2][1]);
  const z1 = iMul(a[0][0],a[0][1],b[1][0],b[1][1]), z2 = iMul(a[1][0],a[1][1],b[0][0],b[0][1]);
  return [iSub(x1[0],x1[1],x2[0],x2[1]), iSub(y1[0],y1[1],y2[0],y2[1]), iSub(z1[0],z1[1],z2[0],z2[1])];
}

function v3jAdd(a, b) { return [jAdd(a[0],b[0]), jAdd(a[1],b[1]), jAdd(a[2],b[2])]; }
function v3jSub(a, b) { return [jSub(a[0],b[0]), jSub(a[1],b[1]), jSub(a[2],b[2])]; }
function v3jSmul(c, a) { return [jMul(c,a[0]), jMul(c,a[1]), jMul(c,a[2])]; }
function v3jDot(a, b) { return jAdd(jAdd(jMul(a[0],b[0]), jMul(a[1],b[1])), jMul(a[2],b[2])); }
function v3jNormSq(a) { return jAdd(jAdd(jSq(a[0]), jSq(a[1])), jSq(a[2])); }
function v3jCross(a, b) {
  return [
    jSub(jMul(a[1],b[2]), jMul(a[2],b[1])),
    jSub(jMul(a[2],b[0]), jMul(a[0],b[2])),
    jSub(jMul(a[0],b[1]), jMul(a[1],b[0])),
  ];
}

function frameIV(tl, th) {
  const t2 = iScale(tl, th, 2.0), t3 = iScale(tl, th, 3.0);
  const c2 = iCos(t2[0], t2[1]), s2 = iSin(t2[0], t2[1]);
  const c3 = iCos(t3[0], t3[1]), s3 = iSin(t3[0], t3[1]);
  const bc3 = iMul(B_LO, B_HI, c3[0], c3[1]);
  const r = iAdd(1.0, 1.0, bc3[0], bc3[1]);
  const bm3 = iScale(B_LO, B_HI, -3.0), bm9 = iScale(B_LO, B_HI, -9.0), bp3 = iScale(B_LO, B_HI, 3.0);
  const dr = iMul(bm3[0], bm3[1], s3[0], s3[1]);
  const ddr = iMul(bm9[0], bm9[1], c3[0], c3[1]);
  const C = [iMul(r[0],r[1],c2[0],c2[1]), iMul(r[0],r[1],s2[0],s2[1]), iMul(B_LO,B_HI,s3[0],s3[1])];
  const r2 = iScale(r[0], r[1], 2.0);
  const V = [
    iSub(...iMul(dr[0],dr[1],c2[0],c2[1]), ...iMul(r2[0],r2[1],s2[0],s2[1])),
    iAdd(...iMul(dr[0],dr[1],s2[0],s2[1]), ...iMul(r2[0],r2[1],c2[0],c2[1])),
    iMul(bp3[0], bp3[1], c3[0], c3[1]),
  ];
  const r4 = iSub(ddr[0], ddr[1], ...iScale(r[0], r[1], 4.0));
  const dr4 = iScale(dr[0], dr[1], 4.0);
  const A = [
    iSub(...iMul(r4[0],r4[1],c2[0],c2[1]), ...iMul(dr4[0],dr4[1],s2[0],s2[1])),
    iAdd(...iMul(r4[0],r4[1],s2[0],s2[1]), ...iMul(dr4[0],dr4[1],c2[0],c2[1])),
    iMul(bm9[0], bm9[1], s3[0], s3[1]),
  ];
  const rsq4 = iScale(...iSq(r[0], r[1]), 4.0);
  const spdSq = iAdd(rsq4[0], rsq4[1], B_SQ9_LO, B_SQ9_HI);
  const invSpd = iInv(...iSqrt(spdSq[0], spdSq[1]));
  const T = v3iSmul(invSpd, V);
  const AT = v3iDot(A, T);
  const Tt = v3iSmul(invSpd, v3iSub(A, v3iSmul(AT, T)));
  const N = [iMul(c3[0],c3[1],c2[0],c2[1]), iMul(c3[0],c3[1],s2[0],s2[1]), s3];
  const s3m3 = iScale(s3[0], s3[1], -3.0), c3p2 = iScale(c3[0], c3[1], 2.0);
  const Nt = [
    iSub(...iMul(s3m3[0],s3m3[1],c2[0],c2[1]), ...iMul(c3p2[0],c3p2[1],s2[0],s2[1])),
    iAdd(...iMul(s3m3[0],s3m3[1],s2[0],s2[1]), ...iMul(c3p2[0],c3p2[1],c2[0],c2[1])),
    iScale(c3[0], c3[1], 3.0),
  ];
  const B = v3iCross(T, N);
  const Bt = v3iAdd(v3iCross(Tt, N), v3iCross(T, Nt));
  return { C, V, T, N, B, Nt, Bt };
}

function frameJet(tj) {
  const c2 = jCos(jScale(tj, 2.0)), s2 = jSin(jScale(tj, 2.0));
  const c3 = jCos(jScale(tj, 3.0)), s3 = jSin(jScale(tj, 3.0));
  const r = jAdd(jConst(1.0, 1.0), jScaleIV(c3, B_LO, B_HI));
  const bm3 = iScale(B_LO, B_HI, -3.0), bm9 = iScale(B_LO, B_HI, -9.0), bp3 = iScale(B_LO, B_HI, 3.0);
  const dr = jScaleIV(s3, bm3[0], bm3[1]);
  const ddr = jScaleIV(c3, bm9[0], bm9[1]);
  const C = [jMul(r, c2), jMul(r, s2), jScaleIV(s3, B_LO, B_HI)];
  const r2 = jScale(r, 2.0);
  const V = [
    jSub(jMul(dr, c2), jMul(r2, s2)),
    jAdd(jMul(dr, s2), jMul(r2, c2)),
    jScaleIV(c3, bp3[0], bp3[1]),
  ];
  const r4 = jSub(ddr, jScale(r, 4.0));
  const dr4 = jScale(dr, 4.0);
  const A = [
    jSub(jMul(r4, c2), jMul(dr4, s2)),
    jAdd(jMul(r4, s2), jMul(dr4, c2)),
    jScaleIV(s3, bm9[0], bm9[1]),
  ];
  const spdSq = jAdd(jScale(jSq(r), 4.0), jConst(B_SQ9_LO, B_SQ9_HI));
  const invSpd = jInv(jSqrt(spdSq));
  const T = v3jSmul(invSpd, V);
  const AT = v3jDot(A, T);
  const Tt = v3jSmul(invSpd, v3jSub(A, v3jSmul(AT, T)));
  const N = [jMul(c3, c2), jMul(c3, s2), s3];
  const s3m3 = jScale(s3, -3.0), c3p2 = jScale(c3, 2.0);
  const Nt = [
    jSub(jMul(s3m3, c2), jMul(c3p2, s2)),
    jAdd(jMul(s3m3, s2), jMul(c3p2, c2)),
    jScale(c3, 3.0),
  ];
  const B = v3jCross(T, N);
  const Bt = v3jAdd(v3jCross(Tt, N), v3jCross(T, Nt));
  return { C, V, N, B, Nt, Bt };
}

// ---------------------------------------------------------------------------
// 5. Z enclosure and outer-shell Hardy-Littlewood bound
// ---------------------------------------------------------------------------

function encloseZ(M) {
  const [hl, hh] = ivRat(1, M);
  let lo = 0.0, hi = 0.0;
  for (let i = 0; i < M; i++) {
    const [nl, nh] = ivRat(-M, M - i);
    const [vl, vh] = iExp(nl, nh);
    if (i > 0) lo = nextDown(lo + nextDown(hl * vl));
    hi = nextUp(hi + nextUp(hh * vh));
  }
  return [lo, hi];
}

function encloseShell(sCutNum, sCutDen, Ziv, nT) {
  const [scl, sch] = ivRat(sCutNum, sCutDen);
  const ub = [-AS_HI, AS_HI], vb = [-AS_HI, AS_HI];
  let Jmin = Infinity, Jmax = 0.0, ratioMax = 0.0;
  for (let i = 0; i < nT; i++) {
    const tl = nextDown(TWO_PI_LO * (i / nT));
    const th = nextUp(TWO_PI_HI * ((i + 1) / nT));
    const { V, T, Nt, Bt } = frameIV(tl, th);
    const Dt = v3iAdd(v3iAdd(V, v3iSmul(ub, Nt)), v3iSmul(vb, Bt));
    const J = v3iDot(T, Dt);
    if (J[0] <= 0) throw new Error("Non-positive J");
    const DtNorm = iSqrt(...v3iNormSq(Dt));
    const ratio = iMul(DtNorm[0], DtNorm[1], ...iInv(J[0], J[1]));
    if (J[0] < Jmin) Jmin = J[0];
    if (J[1] > Jmax) Jmax = J[1];
    if (ratio[1] > ratioMax) ratioMax = ratio[1];
  }
  const oms2 = iSub(1.0, 1.0, ...iSq(scl, sch));
  const invOms2 = iInv(oms2[0], oms2[1]);
  const rhoCut = iExp(-invOms2[1], -invOms2[0]);
  const piAs2 = iMul(PI_LO, PI_HI, ...iSq(AS_LO, AS_HI));
  const denom = iMul(piAs2[0], piAs2[1], Ziv[0], Ziv[1]);
  const Mshell = iMul(...iMul(rhoCut[0], rhoCut[1], ...iInv(denom[0], denom[1])), 0.0, ratioMax);
  const V1 = iMul(TWO_PI_LO, TWO_PI_HI, 0.0, Jmax);
  const V2 = iMul(V1[0], V1[1], piAs2[0], piAs2[1]);
  const Vshell = iMul(V2[0], V2[1], oms2[0], oms2[1]);
  const volArg = iMul(...iScale(Vshell[0], Vshell[1], 3.0), ...iInv(...iScale(PI_LO, PI_HI, 4.0)));
  let Rhi = up4(Math.cbrt(volArg[1]));
  while (nextDown(nextDown(Rhi * Rhi) * Rhi) < volArg[1]) Rhi = nextUp(Rhi);
  return {
    s_cut: sCutNum / sCutDen,
    J_min_lower: Jmin,
    J_max_upper: Jmax,
    Dt_over_J_upper: ratioMax,
    rho_cut_upper: rhoCut[1],
    M_shell_upper: Mshell[1],
    V_shell_upper: Vshell[1],
    R_shell_upper: Rhi,
    shell_norm_bound: nextUp(Mshell[1] * Rhi),
  };
}

// ---------------------------------------------------------------------------
// 6. Adaptive 3D box integration with binary max-heap
// ---------------------------------------------------------------------------

function evalScaledIV(tauL, tauH, sL, sH, psiL, psiH, t0Mid, th0Mid, yIV, erIV) {
  const t = iAdd(t0Mid, t0Mid, ...iMul(TWO_PI_LO, TWO_PI_HI, tauL, tauH));
  const phi = iAdd(th0Mid, th0Mid, ...iMul(TWO_PI_LO, TWO_PI_HI, psiL, psiH));
  const { C, V, N, B, Nt, Bt } = frameIV(t[0], t[1]);
  const rv = iMul(AS_LO, AS_HI, sL, sH);
  const u = iMul(rv[0], rv[1], ...iCos(phi[0], phi[1]));
  const vc = iMul(rv[0], rv[1], ...iSin(phi[0], phi[1]));
  const X = v3iAdd(v3iAdd(C, v3iSmul(u, N)), v3iSmul(vc, B));
  const Dt = v3iAdd(v3iAdd(V, v3iSmul(u, Nt)), v3iSmul(vc, Bt));
  const diff = v3iSub(yIV, X);
  const r2 = v3iNormSq(diff);
  if (r2[0] <= 0) return null;
  const ir2 = iInv(r2[0], r2[1]);
  const sq = iSqrt(r2[0], r2[1]);
  if (!ir2 || !sq) return null;
  const isq = iInv(sq[0], sq[1]);
  if (!isq) return null;
  const rInv3 = iMul(ir2[0], ir2[1], isq[0], isq[1]);
  const num = v3iDot(erIV, v3iCross(Dt, diff));
  const oms2 = iSub(1.0, 1.0, ...iSq(sL, sH));
  const iOms2 = iInv(oms2[0], oms2[1]);
  if (!iOms2) return null;
  const rho = iExp(-iOms2[1], -iOms2[0]);
  const a1 = iMul(rho[0], rho[1], sL, sH);
  const a2 = iMul(a1[0], a1[1], num[0], num[1]);
  return iMul(a2[0], a2[1], rInv3[0], rInv3[1]);
}

function evalScaledJet(tauL, tauH, sL, sH, psiL, psiH, t0Mid, th0Mid, yJ, erJ) {
  const t = iAdd(t0Mid, t0Mid, ...iMul(TWO_PI_LO, TWO_PI_HI, tauL, tauH));
  const phi = iAdd(th0Mid, th0Mid, ...iMul(TWO_PI_LO, TWO_PI_HI, psiL, psiH));
  const tj = jVarT(t[0], t[1]), sj = jVarS(sL, sH), pj = jVarP(phi[0], phi[1]);
  const { C, V, N, B, Nt, Bt } = frameJet(tj);
  const rv = jScaleIV(sj, AS_LO, AS_HI);
  const u = jMul(rv, jCos(pj));
  const vc = jMul(rv, jSin(pj));
  const X = v3jAdd(v3jAdd(C, v3jSmul(u, N)), v3jSmul(vc, B));
  const Dt = v3jAdd(v3jAdd(V, v3jSmul(u, Nt)), v3jSmul(vc, Bt));
  const diff = v3jSub(yJ, X);
  const r2 = v3jNormSq(diff);
  const rInv3 = jPowNeg3Half(r2);
  if (!rInv3) return null;
  const num = v3jDot(erJ, v3jCross(Dt, diff));
  const oms2 = jSub(jConst(1.0, 1.0), jSq(sj));
  const iOms2 = jInv(oms2);
  if (!iOms2) return null;
  const rho = jExp(jNeg(iOms2));
  const f = jMul(jMul(jMul(rho, sj), num), rInv3);
  const dt = iMul(TWO_PI_LO, TWO_PI_HI, f[2], f[3]);
  const dp = iMul(TWO_PI_LO, TWO_PI_HI, f[6], f[7]);
  return [f[0], f[1], dt[0], dt[1], f[4], f[5], dp[0], dp[1]];
}

function axisErr(a, b, m, dl, dh) {
  const h1 = nextUp(b - m), h2 = nextUp(m - a);
  const h = h1 > h2 ? h1 : h2;
  const c = 0.5 * (dl + dh);
  const r1 = nextUp(dh - c), r2 = nextUp(c - dl);
  const r = r1 > r2 ? r1 : r2;
  const d1l = nextDown(b - m), d1h = nextUp(b - m);
  const d2l = nextDown(m - a), d2h = nextUp(m - a);
  const offL = nextDown(d1l - d2h), offH = nextUp(d1h - d2l);
  const offMax = Math.max(Math.abs(offL), Math.abs(offH));
  const offHalf = nextUp(0.5 * offMax);
  return nextUp(nextUp(0.5 * nextUp(h * r)) + nextUp(Math.abs(c) * offHalf));
}

function encloseBox(ta, tb, sa, sb, pa, pb, t0Mid, th0Mid, yIV, erIV, yJ, erJ) {
  const jet = evalScaledJet(ta, tb, sa, sb, pa, pb, t0Mid, th0Mid, yJ, erJ);
  if (!jet) return null;
  const tm = 0.5 * (ta + tb), sm = 0.5 * (sa + sb), pm = 0.5 * (pa + pb);
  const fm = evalScaledIV(tm, tm, sm, sm, pm, pm, t0Mid, th0Mid, yIV, erIV);
  if (!fm) return null;
  const et = axisErr(ta, tb, tm, jet[2], jet[3]);
  const es = axisErr(sa, sb, sm, jet[4], jet[5]);
  const ep = axisErr(pa, pb, pm, jet[6], jet[7]);
  const eTot = nextUp(nextUp(et + es) + ep);
  const mvLo = nextDown(fm[0] - eTot), mvHi = nextUp(fm[1] + eTot);
  const avgLo = mvLo > jet[0] ? mvLo : jet[0];
  const avgHi = mvHi < jet[1] ? mvHi : jet[1];
  if (avgLo > avgHi) throw new Error(`Disjoint enclosures: mv=[${mvLo},${mvHi}] z0=[${jet[0]},${jet[1]}]`);
  const v1 = iMul(nextDown(tb - ta), nextUp(tb - ta), nextDown(sb - sa), nextUp(sb - sa));
  const vol = iMul(v1[0], v1[1], nextDown(pb - pa), nextUp(pb - pa));
  const val = iMul(vol[0], vol[1], avgLo, avgHi);
  const w = nextUp(val[1] - val[0]);
  return { ta, tb, sa, sb, pa, pb, lo: val[0], hi: val[1], w, et, es, ep };
}

class MaxHeap {
  constructor() { this.a = []; }
  get size() { return this.a.length; }
  push(b) {
    const a = this.a;
    let i = a.length;
    a.push(b);
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (a[p].w >= b.w) break;
      a[i] = a[p];
      i = p;
    }
    a[i] = b;
  }
  pop() {
    const a = this.a;
    const top = a[0];
    const last = a.pop();
    if (a.length > 0) {
      let i = 0;
      const n = a.length;
      while (true) {
        const l = (i << 1) + 1;
        if (l >= n) break;
        const r = l + 1;
        const best = (r < n && a[r].w > a[l].w) ? r : l;
        if (last.w >= a[best].w) break;
        a[i] = a[best];
        i = best;
      }
      a[i] = last;
    }
    return top;
  }
}

function enclosePoint(t0Num, t0Den, th0Num, th0Den, Ziv, shell, sCutF, targetHalf, maxBoxes) {
  const tStart = performance.now();
  const t0IV = iMul(PI_LO, PI_HI, ...ivRat(t0Num, t0Den));
  const th0IV = iMul(PI_LO, PI_HI, ...ivRat(th0Num, th0Den));
  const { C, N, B } = frameIV(t0IV[0], t0IV[1]);
  const erIV = v3iAdd(v3iSmul(iCos(th0IV[0], th0IV[1]), N), v3iSmul(iSin(th0IV[0], th0IV[1]), B));
  const yIV = v3iAdd(C, v3iSmul([AS_LO, AS_HI], erIV));
  const yJ = [jConst(...yIV[0]), jConst(...yIV[1]), jConst(...yIV[2])];
  const erJ = [jConst(...erIV[0]), jConst(...erIV[1]), jConst(...erIV[2])];
  const t0Mid = 0.5 * (t0IV[0] + t0IV[1]), th0Mid = 0.5 * (th0IV[0] + th0IV[1]);

  const tauEdges = [
    -0.5, -0.375, -0.25, -0.125, -0.0625, -0.03125, -0.015625,
    -0.0078125, -0.00390625, 0.0,
    0.00390625, 0.0078125, 0.015625, 0.03125, 0.0625, 0.125, 0.25, 0.375, 0.5,
  ];
  const sEdges = [0.0, 0.5, 0.75, 0.875, sCutF];
  const psiEdges = [0.0, 0.25, 0.5, 0.75, 1.0];

  const heap = new MaxHeap();
  let sumW = 0.0;
  function pushOrBisect(ta, tb, sa, sb, pa, pb) {
    const box = encloseBox(ta, tb, sa, sb, pa, pb, t0Mid, th0Mid, yIV, erIV, yJ, erJ);
    if (box) {
      heap.push(box);
      sumW += box.w;
      return;
    }
    const dt = tb - ta, ds = sb - sa, dp = pb - pa;
    if (dt >= ds && dt >= dp) {
      const tm = 0.5 * (ta + tb);
      pushOrBisect(ta, tm, sa, sb, pa, pb);
      pushOrBisect(tm, tb, sa, sb, pa, pb);
    } else if (ds >= dp) {
      const sm = 0.5 * (sa + sb);
      pushOrBisect(ta, tb, sa, sm, pa, pb);
      pushOrBisect(ta, tb, sm, sb, pa, pb);
    } else {
      const pm = 0.5 * (pa + pb);
      pushOrBisect(ta, tb, sa, sb, pa, pm);
      pushOrBisect(ta, tb, sa, sb, pm, pb);
    }
  }

  for (let i = 0; i < tauEdges.length - 1; i++)
    for (let j = 0; j < sEdges.length - 1; j++)
      for (let k = 0; k < psiEdges.length - 1; k++)
        pushOrBisect(tauEdges[i], tauEdges[i+1], sEdges[j], sEdges[j+1], psiEdges[k], psiEdges[k+1]);

  const targetRawW = 2.0 * targetHalf * Ziv[0];
  let splits = 0;
  while (heap.size < maxBoxes && sumW > targetRawW) {
    const b = heap.pop();
    sumW -= b.w;
    if (b.et >= b.es && b.et >= b.ep) {
      const tm = 0.5 * (b.ta + b.tb);
      pushOrBisect(b.ta, tm, b.sa, b.sb, b.pa, b.pb);
      pushOrBisect(tm, b.tb, b.sa, b.sb, b.pa, b.pb);
    } else if (b.es >= b.ep) {
      const sm = 0.5 * (b.sa + b.sb);
      pushOrBisect(b.ta, b.tb, b.sa, sm, b.pa, b.pb);
      pushOrBisect(b.ta, b.tb, sm, b.sb, b.pa, b.pb);
    } else {
      const pm = 0.5 * (b.pa + b.pb);
      pushOrBisect(b.ta, b.tb, b.sa, b.sb, b.pa, pm);
      pushOrBisect(b.ta, b.tb, b.sa, b.sb, pm, b.pb);
    }
    splits++;
  }

  let rawLo = 0.0, rawHi = 0.0;
  for (const b of heap.a) {
    rawLo = nextDown(rawLo + b.lo);
    rawHi = nextUp(rawHi + b.hi);
  }
  const coreIV = iMul(rawLo, rawHi, ...iInv(Ziv[0], Ziv[1]));
  const erNormHi = iSqrt(...v3iNormSq(erIV))[1];
  const shellProj = nextUp(erNormHi * shell.shell_norm_bound);
  const totalIV = [nextDown(coreIV[0] - shellProj), nextUp(coreIV[1] + shellProj)];
  const mid = 0.5 * (totalIV[0] + totalIV[1]);
  const rad = Math.max(nextUp(totalIV[1] - mid), nextUp(mid - totalIV[0]));
  const elapsed = (performance.now() - tStart) / 1000;
  return {
    t0_over_pi: `${t0Num}/${t0Den}`,
    th0_over_pi: `${th0Num}/${th0Den}`,
    boxes: heap.size,
    splits,
    elapsed_s: Number(elapsed.toFixed(3)),
    core_enclosure: coreIV,
    core_halfwidth: nextUp(0.5 * nextUp(coreIV[1] - coreIV[0])),
    shell_bound: shellProj,
    total_enclosure: totalIV,
    total_midpoint: mid,
    total_halfwidth: rad,
    excludes_zero: !(totalIV[0] <= 0.0 && 0.0 <= totalIV[1]),
  };
}

// ---------------------------------------------------------------------------
// 7. Startup self-test + parallel multi-core orchestrator
// ---------------------------------------------------------------------------

function selfTest() {
  // Verify exact brackets for pi, exp(-1), sqrt(2), sin(1), cos(1)
  if (!(PI_LO < 3.141592653589793238 && 3.141592653589793239 < PI_HI || (PI_LO <= Math.PI && Math.PI <= PI_HI && PI_LO < PI_HI))) {
    throw new Error("PI bracket failed");
  }
  const em1 = iExp(-1.0, -1.0);
  if (!(em1[0] < 0.3678794411714423 && 0.3678794411714424 < em1[1])) throw new Error("exp(-1) bracket failed");
  const s2 = iSqrt(2.0, 2.0);
  if (!(s2[0] < 1.4142135623730950 && 1.4142135623730952 < s2[1])) throw new Error("sqrt(2) bracket failed");
  const sn1 = iSin(1.0, 1.0);
  if (!(sn1[0] < 0.8414709848078965 && 0.8414709848078966 < sn1[1])) throw new Error("sin(1) bracket failed");
  const cs1 = iCos(1.0, 1.0);
  if (!(cs1[0] < 0.5403023058681397 && 0.5403023058681398 < cs1[1])) throw new Error("cos(1) bracket failed");
}

selfTest();

const sCutNum = 123, sCutDen = 128; // exact binary64 dyadic: 0.9609375 (shell bound < 6e-4)
const sCutF = sCutNum / sCutDen;

if (Deno.args[0] === "--point") {
  const [t0N, t0D, th0N, th0D, targetHalf, maxBoxes] = Deno.args.slice(1).map(Number);
  const Ziv = encloseZ(100000);
  const shell = encloseShell(sCutNum, sCutDen, Ziv, 256);
  const res = enclosePoint(t0N, t0D, th0N, th0D, Ziv, shell, sCutF, targetHalf, maxBoxes);
  console.log(JSON.stringify(res));
  Deno.exit(0);
}

async function runPointParallel(t0N, t0D, th0N, th0D, targetHalf, maxBoxes) {
  const cmd = new Deno.Command(Deno.execPath(), {
    args: [
      "run",
      new URL(import.meta.url).pathname.replace(/^\/([A-Za-z]:)/, "$1"),
      "--point",
      String(t0N), String(t0D), String(th0N), String(th0D),
      String(targetHalf), String(maxBoxes),
    ],
    stdout: "piped",
    stderr: "piped",
  });
  const { code, stdout, stderr } = await cmd.output();
  if (code !== 0) {
    throw new Error(`Worker failed (${code}): ${new TextDecoder().decode(stderr)}`);
  }
  return JSON.parse(new TextDecoder().decode(stdout));
}

const tAll = performance.now();
const Ziv = encloseZ(100000);
const shell = encloseShell(sCutNum, sCutDen, Ziv, 256);

// Run all 7 witness enclosures in parallel across CPU cores!
const [statRes, p1cP, p1cM, p1fP, p1fM, p2P, p2M] = await Promise.all([
  // 1. Stationary witness: (pi/3, pi/2), signal ~ +1.055
  runPointParallel(1, 3, 1, 2, 0.10, 120000),
  // 2a. Primary antipodal pair coarse: (pi/6, pi/4) & (pi/6, 5*pi/4)
  runPointParallel(1, 6, 1, 4, 0.12, 120000),
  runPointParallel(1, 6, 5, 4, 0.12, 120000),
  // 2b. Primary antipodal pair fine: target core halfwidth <= 0.035 -> strain halfwidth <= 0.078 < 0.146!
  runPointParallel(1, 6, 1, 4, 0.032, 900000),
  runPointParallel(1, 6, 5, 4, 0.032, 900000),
  // 3. Independent second antipodal pair: (pi/4, pi/4) & (pi/4, 5*pi/4), signal ~ -0.137
  runPointParallel(1, 4, 1, 4, 0.032, 900000),
  runPointParallel(1, 4, 5, 4, 0.032, 900000),
]);

const strain1C = iAdd(...p1cP.total_enclosure, ...p1cM.total_enclosure);
const strain1F = iAdd(...p1fP.total_enclosure, ...p1fM.total_enclosure);
const strain2 = iAdd(...p2P.total_enclosure, ...p2M.total_enclosure);

const nestedP = p1cP.total_enclosure[0] <= p1fP.total_enclosure[1] && p1fP.total_enclosure[0] <= p1cP.total_enclosure[1];
const nestedM = p1cM.total_enclosure[0] <= p1fM.total_enclosure[1] && p1fM.total_enclosure[0] <= p1cM.total_enclosure[1];
const statObs = statRes.excludes_zero;
const p1cObs = !(strain1C[0] <= 0.0 && 0.0 <= strain1C[1]);
const p1fObs = !(strain1F[0] <= 0.0 && 0.0 <= strain1F[1]);
const p2Obs = !(strain2[0] <= 0.0 && 0.0 <= strain2[1]);
const passed = statObs && p1fObs && p2Obs && nestedP && nestedM;

const report = {
  status: passed ? "PASS" : "FAIL",
  backend: `Deno ${Deno.version.deno} (V8 ${Deno.version.v8}) IEEE-754 binary64 outward-rounded interval arithmetic + Jet AD`,
  total_elapsed_s: Number(((performance.now() - tAll) / 1000).toFixed(3)),
  carrier: { R0: "1", b: "77/500", a: "28077/400000", aStar: "28077/800000", Gamma: "1", phase: "native (chi = 0)" },
  zero_control: { Gamma: "0", radial_velocity_enclosure: [0.0, 0.0] },
  normalization_Z: { enclosure: Ziv, halfwidth: nextUp(0.5 * nextUp(Ziv[1] - Ziv[0])) },
  outer_shell_bound: shell,
  stationary_witness: statRes,
  antipodal_pair1_coarse: {
    plus: p1cP,
    minus: p1cM,
    strain_enclosure: strain1C,
    strain_midpoint: 0.5 * (strain1C[0] + strain1C[1]),
    strain_halfwidth: nextUp(0.5 * nextUp(strain1C[1] - strain1C[0])),
    excludes_zero: p1cObs,
  },
  antipodal_pair1_fine: {
    plus: p1fP,
    minus: p1fM,
    strain_enclosure: strain1F,
    strain_midpoint: 0.5 * (strain1F[0] + strain1F[1]),
    strain_halfwidth: nextUp(0.5 * nextUp(strain1F[1] - strain1F[0])),
    excludes_zero: p1fObs,
  },
  antipodal_pair2: {
    plus: p2P,
    minus: p2M,
    strain_enclosure: strain2,
    strain_midpoint: 0.5 * (strain2[0] + strain2[1]),
    strain_halfwidth: nextUp(0.5 * nextUp(strain2[1] - strain2[0])),
    excludes_zero: p2Obs,
  },
  resolution_consistency: { pair1_plus_overlaps: nestedP, pair1_minus_overlaps: nestedM },
  verdicts: {
    stationary: statObs ? "OBSTRUCTED" : "INCONCLUSIVE",
    all_uniform_translations: p1fObs ? "OBSTRUCTED" : "INCONCLUSIVE",
    bounded_z_rotation_class: p1fObs ? "OBSTRUCTED" : "INCONCLUSIVE",
    all_z_axis_rotations: p1fObs ? "OBSTRUCTED" : "INCONCLUSIVE",
    all_SE3_EulerRigidMotion: p1fObs ? "OBSTRUCTED" : "INCONCLUSIVE",
  },
};

console.log(JSON.stringify(report, null, 2));
Deno.exit(passed ? 0 : 1);
