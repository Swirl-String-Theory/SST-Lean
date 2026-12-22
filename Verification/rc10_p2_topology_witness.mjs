/**
 * RC10 P2 — Validated outward-rounded IEEE-754 binary64 interval obstruction witnesses
 * across comparative vortex topologies:
 *   1. Unknotted vortex ring (control, R0 = 1, aStar = 1/10)
 *   2. T(2,3) Ruban trefoil (R0 = 1, b = 77/500, aStar = 28077/800000)
 *   3. T(3,2) swapped trefoil (R0 = 1, b = 77/500, aStar = 28077/800000)
 *   4. T(2,5) cinquefoil (R0 = 1, b = 77/500, aStar = 1/40)
 *   5. T(5,2) swapped cinquefoil (R0 = 1, b = 77/500, aStar = 1/40)
 *   6. T(3,4) torus knot (R0 = 1, b = 77/500, aStar = 1/50)
 *   7. Hopf link (2 linked circles, R0 = 1, aStar = 1/16, Gamma1 = Gamma2 = 1)
 *   8. Borromean rings (3 linked ellipses A=1, B=1/2, aStar = 1/40, Gamma = 1 each)
 *
 * Every topology uses the exact same outward-rounded interval arithmetic, 1st-order
 * Jet AD, Mean-Value Midpoint Integration Theorem, monotone Z enclosure, and
 * Hardy-Littlewood outer-shell bound as P1 (audited in RC10_P1A_OBSTRUCTION_AUDIT.md).
 *
 * Policy: NEVER assign OBSTRUCTED unless the certified antipodal strain interval
 * strictly excludes 0; otherwise report INCONCLUSIVE.
 */

const _f64 = new Float64Array(1);
const _u64 = new BigUint64Array(_f64.buffer);

function nextUp(x) {
  if (!Number.isFinite(x)) throw new Error(`nextUp non-finite: ${x}`);
  if (x === 0) return Number.MIN_VALUE;
  _f64[0] = x;
  if (x > 0) _u64[0] += 1n; else _u64[0] -= 1n;
  return _f64[0];
}
function nextDown(x) {
  if (!Number.isFinite(x)) throw new Error(`nextDown non-finite: ${x}`);
  if (x === 0) return -Number.MIN_VALUE;
  _f64[0] = x;
  if (x > 0) _u64[0] -= 1n; else _u64[0] += 1n;
  return _f64[0];
}
function up4(x) { return nextUp(nextUp(nextUp(nextUp(x)))); }
function down4(x) { return nextDown(nextDown(nextDown(nextDown(x)))); }
function ivRat(num, den) {
  if (num === 0) return [0.0, 0.0];
  const q = num / den;
  return [nextDown(q), nextUp(q)];
}

const PI_LO = nextDown(3.14159265358979323846);
const PI_HI = nextUp(3.14159265358979323846);
const TWO_PI_LO = nextDown(2.0 * PI_LO);
const TWO_PI_HI = nextUp(2.0 * PI_HI);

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
  let lo = down4(sa < sb ? sa : sb), hi = up4(sa > sb ? sa : sb);
  const kMin = Math.floor(a / TWO_PI_HI - 0.75) - 1;
  const kMax = Math.ceil(b / TWO_PI_LO + 0.75) + 1;
  for (let k = kMin; k <= kMax; k++) {
    const [pMaxL, pMaxH] = iScale(PI_LO, PI_HI, 2 * k + 0.5);
    if (pMaxH >= a && pMaxL <= b) hi = 1.0;
    const [pMinL, pMinH] = iScale(PI_LO, PI_HI, 2 * k + 1.5);
    if (pMinH >= a && pMinL <= b) lo = -1.0;
  }
  return [lo < -1.0 ? -1.0 : lo, hi > 1.0 ? 1.0 : hi];
}
function iCos(a, b) {
  if (b - a >= TWO_PI_LO) return [-1.0, 1.0];
  const ca = Math.cos(a), cb = Math.cos(b);
  let lo = down4(ca < cb ? ca : cb), hi = up4(ca > cb ? ca : cb);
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

// First-order Jet AD
function jConst(l, h) { return [l, h, 0, 0, 0, 0, 0, 0]; }
function jVarT(l, h)  { return [l, h, 1, 1, 0, 0, 0, 0]; }
function jVarS(l, h)  { return [l, h, 0, 0, 1, 1, 0, 0]; }
function jVarP(l, h)  { return [l, h, 0, 0, 0, 0, 1, 1]; }
function jNeg(a) { return [-a[1], -a[0], -a[3], -a[2], -a[5], -a[4], -a[7], -a[6]]; }
function jAdd(a, b) {
  return [
    nextDown(a[0]+b[0]), nextUp(a[1]+b[1]), nextDown(a[2]+b[2]), nextUp(a[3]+b[3]),
    nextDown(a[4]+b[4]), nextUp(a[5]+b[5]), nextDown(a[6]+b[6]), nextUp(a[7]+b[7]),
  ];
}
function jSub(a, b) {
  return [
    nextDown(a[0]-b[1]), nextUp(a[1]-b[0]), nextDown(a[2]-b[3]), nextUp(a[3]-b[2]),
    nextDown(a[4]-b[5]), nextUp(a[5]-b[4]), nextDown(a[6]-b[7]), nextUp(a[7]-b[6]),
  ];
}
function jMul(a, b) {
  const v = iMul(a[0],a[1],b[0],b[1]);
  const dt1 = iMul(a[2],a[3],b[0],b[1]), dt2 = iMul(a[0],a[1],b[2],b[3]);
  const ds1 = iMul(a[4],a[5],b[0],b[1]), ds2 = iMul(a[0],a[1],b[4],b[5]);
  const dp1 = iMul(a[6],a[7],b[0],b[1]), dp2 = iMul(a[0],a[1],b[6],b[7]);
  return [
    v[0], v[1], nextDown(dt1[0]+dt2[0]), nextUp(dt1[1]+dt2[1]),
    nextDown(ds1[0]+ds2[0]), nextUp(ds1[1]+ds2[1]), nextDown(dp1[0]+dp2[0]), nextUp(dp1[1]+dp2[1]),
  ];
}
function jScale(a, c) {
  const v = iScale(a[0],a[1],c), dt = iScale(a[2],a[3],c), ds = iScale(a[4],a[5],c), dp = iScale(a[6],a[7],c);
  return [v[0],v[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}
function jScaleIV(a, cl, ch) {
  const v = iMul(cl,ch,a[0],a[1]), dt = iMul(cl,ch,a[2],a[3]), ds = iMul(cl,ch,a[4],a[5]), dp = iMul(cl,ch,a[6],a[7]);
  return [v[0],v[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}
function jSq(a) {
  const v = iSq(a[0],a[1]), tv = iScale(a[0],a[1],2.0);
  const dt = iMul(tv[0],tv[1],a[2],a[3]), ds = iMul(tv[0],tv[1],a[4],a[5]), dp = iMul(tv[0],tv[1],a[6],a[7]);
  return [v[0],v[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}
function jInv(a) {
  const iv = iInv(a[0],a[1]); if (!iv) return null;
  const sq = iSq(iv[0],iv[1]), nl = -sq[1], nh = -sq[0];
  const dt = iMul(nl,nh,a[2],a[3]), ds = iMul(nl,nh,a[4],a[5]), dp = iMul(nl,nh,a[6],a[7]);
  return [iv[0],iv[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}
function jSqrt(a) {
  const sv = iSqrt(a[0],a[1]); if (!sv) return null;
  const hi = iInv(nextDown(2.0*sv[0]), nextUp(2.0*sv[1])); if (!hi) return null;
  const dt = iMul(hi[0],hi[1],a[2],a[3]), ds = iMul(hi[0],hi[1],a[4],a[5]), dp = iMul(hi[0],hi[1],a[6],a[7]);
  return [sv[0],sv[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}
function jPowNeg3Half(a) {
  if (a[0] <= 0) return null;
  const sv = iSqrt(a[0],a[1]); if (!sv) return null;
  const iv = iInv(a[0],a[1]), isv = iInv(sv[0],sv[1]); if (!iv || !isv) return null;
  const val = iMul(iv[0],iv[1],isv[0],isv[1]);
  const vi = iMul(val[0],val[1],iv[0],iv[1]);
  const fac = iScale(vi[0],vi[1],-1.5);
  const dt = iMul(fac[0],fac[1],a[2],a[3]), ds = iMul(fac[0],fac[1],a[4],a[5]), dp = iMul(fac[0],fac[1],a[6],a[7]);
  return [val[0],val[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}
function jExp(a) {
  const ev = iExp(a[0],a[1]);
  const dt = iMul(ev[0],ev[1],a[2],a[3]), ds = iMul(ev[0],ev[1],a[4],a[5]), dp = iMul(ev[0],ev[1],a[6],a[7]);
  return [ev[0],ev[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}
function jSin(a) {
  const sv = iSin(a[0],a[1]), cv = iCos(a[0],a[1]);
  const dt = iMul(cv[0],cv[1],a[2],a[3]), ds = iMul(cv[0],cv[1],a[4],a[5]), dp = iMul(cv[0],cv[1],a[6],a[7]);
  return [sv[0],sv[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}
function jCos(a) {
  const cv = iCos(a[0],a[1]), sv = iSin(a[0],a[1]), nl = -sv[1], nh = -sv[0];
  const dt = iMul(nl,nh,a[2],a[3]), ds = iMul(nl,nh,a[4],a[5]), dp = iMul(nl,nh,a[6],a[7]);
  return [cv[0],cv[1], dt[0],dt[1], ds[0],ds[1], dp[0],dp[1]];
}

// 3D vector ops
function v3iAdd(a, b) { return [iAdd(a[0][0],a[0][1],b[0][0],b[0][1]), iAdd(a[1][0],a[1][1],b[1][0],b[1][1]), iAdd(a[2][0],a[2][1],b[2][0],b[2][1])]; }
function v3iSub(a, b) { return [iSub(a[0][0],a[0][1],b[0][0],b[0][1]), iSub(a[1][0],a[1][1],b[1][0],b[1][1]), iSub(a[2][0],a[2][1],b[2][0],b[2][1])]; }
function v3iSmul(c, a) { return [iMul(c[0],c[1],a[0][0],a[0][1]), iMul(c[0],c[1],a[1][0],a[1][1]), iMul(c[0],c[1],a[2][0],a[2][1])]; }
function v3iDot(a, b) {
  const x = iMul(a[0][0],a[0][1],b[0][0],b[0][1]);
  const y = iMul(a[1][0],a[1][1],b[1][0],b[1][1]);
  const z = iMul(a[2][0],a[2][1],b[2][0],b[2][1]);
  return iAdd(...iAdd(x[0],x[1],y[0],y[1]), z[0],z[1]);
}
function v3iNormSq(a) {
  const x = iSq(a[0][0],a[0][1]), y = iSq(a[1][0],a[1][1]), z = iSq(a[2][0],a[2][1]);
  return iAdd(...iAdd(x[0],x[1],y[0],y[1]), z[0],z[1]);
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
  return [jSub(jMul(a[1],b[2]), jMul(a[2],b[1])), jSub(jMul(a[2],b[0]), jMul(a[0],b[2])), jSub(jMul(a[0],b[1]), jMul(a[1],b[0]))];
}

// ---------------------------------------------------------------------------
// Generic curve-component frame builders (IV and Jet)
// ---------------------------------------------------------------------------

function makeTorusComp(p, q, bNum, bDen) {
  const [bL, bH] = ivRat(bNum, bDen);
  const bSqQ2 = iScale(...iSq(bL, bH), q * q);
  const p2 = p * p;
  return {
    kind: "torus", p, q,
    frameIV(tl, th) {
      const tp = iScale(tl, th, p), tq = iScale(tl, th, q);
      const cp = iCos(tp[0], tp[1]), sp = iSin(tp[0], tp[1]);
      const cq = iCos(tq[0], tq[1]), sq = iSin(tq[0], tq[1]);
      const r = iAdd(1.0, 1.0, ...iMul(bL, bH, cq[0], cq[1]));
      const bmq = iScale(bL, bH, -q), bmq2 = iScale(bL, bH, -q * q), bpq = iScale(bL, bH, q);
      const dr = iMul(bmq[0], bmq[1], sq[0], sq[1]);
      const ddr = iMul(bmq2[0], bmq2[1], cq[0], cq[1]);
      const C = [iMul(r[0],r[1],cp[0],cp[1]), iMul(r[0],r[1],sp[0],sp[1]), iMul(bL,bH,sq[0],sq[1])];
      const rp = iScale(r[0], r[1], p);
      const V = [
        iSub(...iMul(dr[0],dr[1],cp[0],cp[1]), ...iMul(rp[0],rp[1],sp[0],sp[1])),
        iAdd(...iMul(dr[0],dr[1],sp[0],sp[1]), ...iMul(rp[0],rp[1],cp[0],cp[1])),
        iMul(bpq[0], bpq[1], cq[0], cq[1]),
      ];
      const rp2 = iSub(ddr[0], ddr[1], ...iScale(r[0], r[1], p2));
      const dr2p = iScale(dr[0], dr[1], 2 * p);
      const A = [
        iSub(...iMul(rp2[0],rp2[1],cp[0],cp[1]), ...iMul(dr2p[0],dr2p[1],sp[0],sp[1])),
        iAdd(...iMul(rp2[0],rp2[1],sp[0],sp[1]), ...iMul(dr2p[0],dr2p[1],cp[0],cp[1])),
        iMul(bmq2[0], bmq2[1], sq[0], sq[1]),
      ];
      const spdSq = iAdd(...iScale(...iSq(r[0], r[1]), p2), bSqQ2[0], bSqQ2[1]);
      const invSpd = iInv(...iSqrt(spdSq[0], spdSq[1]));
      const T = v3iSmul(invSpd, V);
      const AT = v3iDot(A, T);
      const Tt = v3iSmul(invSpd, v3iSub(A, v3iSmul(AT, T)));
      const N = [iMul(cq[0],cq[1],cp[0],cp[1]), iMul(cq[0],cq[1],sp[0],sp[1]), sq];
      const sqmq = iScale(sq[0], sq[1], -q), cqp = iScale(cq[0], cq[1], p);
      const Nt = [
        iSub(...iMul(sqmq[0],sqmq[1],cp[0],cp[1]), ...iMul(cqp[0],cqp[1],sp[0],sp[1])),
        iAdd(...iMul(sqmq[0],sqmq[1],sp[0],sp[1]), ...iMul(cqp[0],cqp[1],cp[0],cp[1])),
        iScale(cq[0], cq[1], q),
      ];
      const B = v3iCross(T, N);
      const Bt = v3iAdd(v3iCross(Tt, N), v3iCross(T, Nt));
      return { C, V, T, N, B, Nt, Bt };
    },
    frameJet(tj) {
      const cp = jCos(jScale(tj, p)), sp = jSin(jScale(tj, p));
      const cq = jCos(jScale(tj, q)), sq = jSin(jScale(tj, q));
      const r = jAdd(jConst(1.0, 1.0), jScaleIV(cq, bL, bH));
      const bmq = iScale(bL, bH, -q), bmq2 = iScale(bL, bH, -q * q), bpq = iScale(bL, bH, q);
      const dr = jScaleIV(sq, bmq[0], bmq[1]);
      const ddr = jScaleIV(cq, bmq2[0], bmq2[1]);
      const C = [jMul(r, cp), jMul(r, sp), jScaleIV(sq, bL, bH)];
      const rp = jScale(r, p);
      const V = [jSub(jMul(dr, cp), jMul(rp, sp)), jAdd(jMul(dr, sp), jMul(rp, cp)), jScaleIV(cq, bpq[0], bpq[1])];
      const rp2 = jSub(ddr, jScale(r, p2));
      const dr2p = jScale(dr, 2 * p);
      const A = [jSub(jMul(rp2, cp), jMul(dr2p, sp)), jAdd(jMul(rp2, sp), jMul(dr2p, cp)), jScaleIV(sq, bmq2[0], bmq2[1])];
      const spdSq = jAdd(jScale(jSq(r), p2), jConst(bSqQ2[0], bSqQ2[1]));
      const invSpd = jInv(jSqrt(spdSq));
      const T = v3jSmul(invSpd, V);
      const AT = v3jDot(A, T);
      const Tt = v3jSmul(invSpd, v3jSub(A, v3jSmul(AT, T)));
      const N = [jMul(cq, cp), jMul(cq, sp), sq];
      const sqmq = jScale(sq, -q), cqp = jScale(cq, p);
      const Nt = [jSub(jMul(sqmq, cp), jMul(cqp, sp)), jAdd(jMul(sqmq, sp), jMul(cqp, cp)), jScale(cq, q)];
      const B = v3jCross(T, N);
      const Bt = v3jAdd(v3jCross(Tt, N), v3jCross(T, Nt));
      return { C, V, N, B, Nt, Bt };
    },
  };
}

// Planar ellipse: C(t) = center + a_ax cos(t) e1 + b_ax sin(t) e2, B = e1 x e2 (const), N = B x T (in-plane outward normal)
function makePlanarEllipseComp(center, e1, e2, aNum, aDen, bNum, bDen) {
  const [aL, aH] = ivRat(aNum, aDen);
  const [bL, bH] = ivRat(bNum, bDen);
  const Bvec = [
    e1[1]*e2[2] - e1[2]*e2[1],
    e1[2]*e2[0] - e1[0]*e2[2],
    e1[0]*e2[1] - e1[1]*e2[0],
  ];
  function linIV(c0, c1, c2) {
    return [0,1,2].map(k => {
      let acc = [center[k], center[k]];
      if (e1[k] !== 0) acc = iAdd(...acc, ...iScale(c1[0], c1[1], e1[k]));
      if (e2[k] !== 0) acc = iAdd(...acc, ...iScale(c2[0], c2[1], e2[k]));
      return acc;
    });
  }
  function lin0IV(c1, c2) {
    return [0,1,2].map(k => {
      let acc = [0.0, 0.0];
      if (e1[k] !== 0) acc = iAdd(...acc, ...iScale(c1[0], c1[1], e1[k]));
      if (e2[k] !== 0) acc = iAdd(...acc, ...iScale(c2[0], c2[1], e2[k]));
      return acc;
    });
  }
  function linJet(c1, c2, withCenter) {
    return [0,1,2].map(k => {
      let acc = withCenter ? jConst(center[k], center[k]) : jConst(0.0, 0.0);
      if (e1[k] !== 0) acc = jAdd(acc, jScale(c1, e1[k]));
      if (e2[k] !== 0) acc = jAdd(acc, jScale(c2, e2[k]));
      return acc;
    });
  }
  const Biv = Bvec.map(x => [x, x]);
  const Ziv = [[0,0],[0,0],[0,0]];
  const Bj = Bvec.map(x => jConst(x, x));
  const Zj = [jConst(0,0), jConst(0,0), jConst(0,0)];
  return {
    kind: "ellipse",
    frameIV(tl, th) {
      const ct = iCos(tl, th), st = iSin(tl, th);
      const act = iMul(aL, aH, ct[0], ct[1]), bst = iMul(bL, bH, st[0], st[1]);
      const nast = iMul(-aH, -aL, st[0], st[1]), bct = iMul(bL, bH, ct[0], ct[1]);
      const nact = [-act[1], -act[0]], nbst = [-bst[1], -bst[0]];
      const C = linIV(0, act, bst);
      const V = lin0IV(nast, bct);
      const A = lin0IV(nact, nbst);
      const spdSq = v3iNormSq(V);
      const invSpd = iInv(...iSqrt(spdSq[0], spdSq[1]));
      const T = v3iSmul(invSpd, V);
      const AT = v3iDot(A, T);
      const Tt = v3iSmul(invSpd, v3iSub(A, v3iSmul(AT, T)));
      // N = T x (-B) = B x (-T) = - (B x T)? Check: for unit circle (cos t, sin t, 0), T = (-sin t, cos t, 0), B = (0,0,1), T x B = (cos t, sin t, 0) = outward normal!
      // Wait: T x N = B requires N = B x T? Let's check: T = (-sin, cos, 0), B = (0,0,1). B x T = (-cos, -sin, 0) (inward). T x (B x T) = B!
      // Or N = T x B = (cos, sin, 0) (outward), then T x N = -B!
      // For right-handed (T, N, B) with T x N = B: take N = T x (-B) = (cos, sin, 0) and B_frame = -B? No: T x (T x (-B)) = -(-B) = +B? Wait:
      // T x (cos, sin, 0) = (-sin, cos, 0) x (cos, sin, 0) = (0, 0, -1) = -e3.
      // So if N = (cos, sin, 0) (outward), then T x N = -e3, which is right-handed with B_frame = T x N = -e3!
      // Let's ALWAYS define N = T x Bvec (outward), B = T x N = -Bvec, so T x N = B ALWAYS holds!
      const N = v3iCross(T, Biv);
      const Nt = v3iCross(Tt, Biv);
      const B = v3iCross(T, N);
      const Bt = Ziv;
      return { C, V, T, N, B, Nt, Bt };
    },
    frameJet(tj) {
      const ct = jCos(tj), st = jSin(tj);
      const act = jScaleIV(ct, aL, aH), bst = jScaleIV(st, bL, bH);
      const nast = jScaleIV(st, -aH, -aL), bct = jScaleIV(ct, bL, bH);
      const C = linJet(act, bst, true);
      const V = linJet(nast, bct, false);
      const A = linJet(jNeg(act), jNeg(bst), false);
      const spdSq = v3jNormSq(V);
      const invSpd = jInv(jSqrt(spdSq));
      const T = v3jSmul(invSpd, V);
      const AT = v3jDot(A, T);
      const Tt = v3jSmul(invSpd, v3jSub(A, v3jSmul(AT, T)));
      const N = v3jCross(T, Bj);
      const Nt = v3jCross(Tt, Bj);
      const B = v3jCross(T, N);
      const Bt = Zj;
      return { C, V, N, B, Nt, Bt };
    },
  };
}

// ---------------------------------------------------------------------------
// Topology catalog (all parameters frozen before evaluation)
// ---------------------------------------------------------------------------

const TOPOLOGIES = {
  unknotted_ring: {
    label: "Unknotted vortex ring (control)",
    aStar: [1, 10], // R0 = 1, reach = 1 >> 0.1
    t0: [0, 1], th0: [1, 4],
    components: [makePlanarEllipseComp([0,0,0], [1,0,0], [0,1,0], 1, 1, 1, 1)],
  },
  T_2_3: {
    label: "T(2,3) Ruban trefoil (P1 baseline)",
    aStar: [28077, 800000],
    t0: [1, 6], th0: [1, 4],
    components: [makeTorusComp(2, 3, 77, 500)],
  },
  T_3_2: {
    label: "T(3,2) swapped trefoil",
    aStar: [28077, 800000],
    t0: [1, 6], th0: [1, 4],
    components: [makeTorusComp(3, 2, 77, 500)],
  },
  T_2_5: {
    label: "T(2,5) cinquefoil",
    aStar: [1, 40],
    t0: [1, 10], th0: [1, 4],
    components: [makeTorusComp(2, 5, 77, 500)],
  },
  T_5_2: {
    label: "T(5,2) swapped cinquefoil",
    aStar: [1, 40],
    t0: [1, 10], th0: [1, 4],
    components: [makeTorusComp(5, 2, 77, 500)],
  },
  T_3_4: {
    label: "T(3,4) torus knot",
    aStar: [1, 50],
    t0: [1, 12], th0: [1, 4],
    components: [makeTorusComp(3, 4, 77, 500)],
  },
  hopf_link: {
    label: "Hopf link (2 linked unit circles, d_min = 1)",
    aStar: [1, 16],
    t0: [1, 4], th0: [1, 4],
    components: [
      makePlanarEllipseComp([0,0,0], [1,0,0], [0,1,0], 1, 1, 1, 1),
      makePlanarEllipseComp([1,0,0], [1,0,0], [0,0,1], 1, 1, 1, 1),
    ],
  },
  borromean_rings: {
    label: "Borromean rings (3 linked ellipses A=1, B=1/2)",
    aStar: [1, 40],
    t0: [1, 4], th0: [1, 4],
    components: [
      makePlanarEllipseComp([0,0,0], [1,0,0], [0,1,0], 1, 1, 1, 2),
      makePlanarEllipseComp([0,0,0], [0,1,0], [0,0,1], 1, 1, 1, 2),
      makePlanarEllipseComp([0,0,0], [0,0,1], [1,0,0], 1, 1, 1, 2),
    ],
  },
};

// ---------------------------------------------------------------------------
// Z, length, Jacobian & outer-shell bounds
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

function certifyCompGeometry(comp, asIV, sCutNum, sCutDen, Ziv, nT) {
  const [scl, sch] = ivRat(sCutNum, sCutDen);
  const ub = [-asIV[1], asIV[1]], vb = [-asIV[1], asIV[1]];
  let Jmin = Infinity, Jmax = 0.0, ratioMax = 0.0;
  let lenLo = 0.0, lenHi = 0.0;
  const dtIV = iScale(TWO_PI_LO, TWO_PI_HI, 1.0 / nT);
  for (let i = 0; i < nT; i++) {
    const tl = nextDown(TWO_PI_LO * (i / nT));
    const th = nextUp(TWO_PI_HI * ((i + 1) / nT));
    const { V, T, Nt, Bt } = comp.frameIV(tl, th);
    const spd = iSqrt(...v3iNormSq(V));
    const dL = iMul(dtIV[0], dtIV[1], spd[0], spd[1]);
    lenLo = nextDown(lenLo + dL[0]);
    lenHi = nextUp(lenHi + dL[1]);
    const Dt = v3iAdd(v3iAdd(V, v3iSmul(ub, Nt)), v3iSmul(vb, Bt));
    const J = v3iDot(T, Dt);
    if (J[0] <= 0) throw new Error(`Non-positive J_min=${J[0]} at i=${i}`);
    const DtNorm = iSqrt(...v3iNormSq(Dt));
    const ratio = iMul(DtNorm[0], DtNorm[1], ...iInv(J[0], J[1]));
    if (J[0] < Jmin) Jmin = J[0];
    if (J[1] > Jmax) Jmax = J[1];
    if (ratio[1] > ratioMax) ratioMax = ratio[1];
  }
  const oms2 = iSub(1.0, 1.0, ...iSq(scl, sch));
  const invOms2 = iInv(oms2[0], oms2[1]);
  const rhoCut = iExp(-invOms2[1], -invOms2[0]);
  const piAs2 = iMul(PI_LO, PI_HI, ...iSq(asIV[0], asIV[1]));
  const denom = iMul(piAs2[0], piAs2[1], Ziv[0], Ziv[1]);
  const Mshell = iMul(...iMul(rhoCut[0], rhoCut[1], ...iInv(denom[0], denom[1])), 0.0, ratioMax);
  const V1 = iMul(TWO_PI_LO, TWO_PI_HI, 0.0, Jmax);
  const V2 = iMul(V1[0], V1[1], piAs2[0], piAs2[1]);
  const Vshell = iMul(V2[0], V2[1], oms2[0], oms2[1]);
  const volArg = iMul(...iScale(Vshell[0], Vshell[1], 3.0), ...iInv(...iScale(PI_LO, PI_HI, 4.0)));
  let Rhi = up4(Math.cbrt(volArg[1]));
  while (nextDown(nextDown(Rhi * Rhi) * Rhi) < volArg[1]) Rhi = nextUp(Rhi);
  return {
    length_enclosure: [lenLo, lenHi],
    J_min_lower: Jmin,
    J_max_upper: Jmax,
    Dt_over_J_upper: ratioMax,
    shell_norm_bound: nextUp(Mshell[1] * Rhi),
  };
}

// ---------------------------------------------------------------------------
// Adaptive 3D box integration over one component
// ---------------------------------------------------------------------------

function evalCompIV(comp, asIV, tauL, tauH, sL, sH, psiL, psiH, t0Mid, th0Mid, yIV, erIV) {
  const t = iAdd(t0Mid, t0Mid, ...iMul(TWO_PI_LO, TWO_PI_HI, tauL, tauH));
  const phi = iAdd(th0Mid, th0Mid, ...iMul(TWO_PI_LO, TWO_PI_HI, psiL, psiH));
  const { C, V, N, B, Nt, Bt } = comp.frameIV(t[0], t[1]);
  const rv = iMul(asIV[0], asIV[1], sL, sH);
  const u = iMul(rv[0], rv[1], ...iCos(phi[0], phi[1]));
  const vc = iMul(rv[0], rv[1], ...iSin(phi[0], phi[1]));
  const X = v3iAdd(v3iAdd(C, v3iSmul(u, N)), v3iSmul(vc, B));
  const Dt = v3iAdd(v3iAdd(V, v3iSmul(u, Nt)), v3iSmul(vc, Bt));
  const diff = v3iSub(yIV, X);
  const r2 = v3iNormSq(diff);
  if (r2[0] <= 0) return null;
  const ir2 = iInv(r2[0], r2[1]), sq = iSqrt(r2[0], r2[1]);
  if (!ir2 || !sq) return null;
  const isq = iInv(sq[0], sq[1]);
  if (!isq) return null;
  const rInv3 = iMul(ir2[0], ir2[1], isq[0], isq[1]);
  const num = v3iDot(erIV, v3iCross(Dt, diff));
  const oms2 = iSub(1.0, 1.0, ...iSq(sL, sH));
  const iOms2 = iInv(oms2[0], oms2[1]);
  if (!iOms2) return null;
  const rho = iExp(-iOms2[1], -iOms2[0]);
  return iMul(...iMul(...iMul(rho[0], rho[1], sL, sH), num[0], num[1]), rInv3[0], rInv3[1]);
}

function evalCompJet(comp, asIV, tauL, tauH, sL, sH, psiL, psiH, t0Mid, th0Mid, yJ, erJ) {
  const t = iAdd(t0Mid, t0Mid, ...iMul(TWO_PI_LO, TWO_PI_HI, tauL, tauH));
  const phi = iAdd(th0Mid, th0Mid, ...iMul(TWO_PI_LO, TWO_PI_HI, psiL, psiH));
  const tj = jVarT(t[0], t[1]), sj = jVarS(sL, sH), pj = jVarP(phi[0], phi[1]);
  const { C, V, N, B, Nt, Bt } = comp.frameJet(tj);
  const rv = jScaleIV(sj, asIV[0], asIV[1]);
  const u = jMul(rv, jCos(pj)), vc = jMul(rv, jSin(pj));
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
  const h1 = nextUp(b - m), h2 = nextUp(m - a), h = h1 > h2 ? h1 : h2;
  const c = 0.5 * (dl + dh);
  const r1 = nextUp(dh - c), r2 = nextUp(c - dl), r = r1 > r2 ? r1 : r2;
  const d1l = nextDown(b - m), d1h = nextUp(b - m);
  const d2l = nextDown(m - a), d2h = nextUp(m - a);
  const offL = nextDown(d1l - d2h), offH = nextUp(d1h - d2l);
  const offHalf = nextUp(0.5 * Math.max(Math.abs(offL), Math.abs(offH)));
  return nextUp(nextUp(0.5 * nextUp(h * r)) + nextUp(Math.abs(c) * offHalf));
}

class MaxHeap {
  constructor() { this.a = []; }
  get size() { return this.a.length; }
  push(b) {
    const a = this.a; let i = a.length; a.push(b);
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (a[p].w >= b.w) break;
      a[i] = a[p]; i = p;
    }
    a[i] = b;
  }
  pop() {
    const a = this.a, top = a[0], last = a.pop();
    if (a.length > 0) {
      let i = 0; const n = a.length;
      while (true) {
        const l = (i << 1) + 1; if (l >= n) break;
        const r = l + 1, best = (r < n && a[r].w > a[l].w) ? r : l;
        if (last.w >= a[best].w) break;
        a[i] = a[best]; i = best;
      }
      a[i] = last;
    }
    return top;
  }
}

function encloseComponentAtPoint(comp, asIV, t0Mid, th0Mid, yIV, erIV, yJ, erJ, Ziv, shellBound, sCutF, targetHalf, maxBoxes, isSelf) {
  const tauEdges = isSelf
    ? [-0.5, -0.375, -0.25, -0.125, -0.0625, -0.03125, -0.015625, -0.0078125, -0.00390625, 0.0,
       0.00390625, 0.0078125, 0.015625, 0.03125, 0.0625, 0.125, 0.25, 0.375, 0.5]
    : [-0.5, -0.375, -0.25, -0.125, 0.0, 0.125, 0.25, 0.375, 0.5];
  const sEdges = [0.0, 0.5, 0.75, 0.875, sCutF];
  const psiEdges = [0.0, 0.25, 0.5, 0.75, 1.0];
  const heap = new MaxHeap();
  let sumW = 0.0;

  function encloseBox(ta, tb, sa, sb, pa, pb) {
    const jet = evalCompJet(comp, asIV, ta, tb, sa, sb, pa, pb, t0Mid, th0Mid, yJ, erJ);
    if (!jet) return null;
    const tm = 0.5*(ta+tb), sm = 0.5*(sa+sb), pm = 0.5*(pa+pb);
    const fm = evalCompIV(comp, asIV, tm, tm, sm, sm, pm, pm, t0Mid, th0Mid, yIV, erIV);
    if (!fm) return null;
    const et = axisErr(ta, tb, tm, jet[2], jet[3]);
    const es = axisErr(sa, sb, sm, jet[4], jet[5]);
    const ep = axisErr(pa, pb, pm, jet[6], jet[7]);
    const eTot = nextUp(nextUp(et + es) + ep);
    const mvLo = nextDown(fm[0] - eTot), mvHi = nextUp(fm[1] + eTot);
    const avgLo = mvLo > jet[0] ? mvLo : jet[0];
    const avgHi = mvHi < jet[1] ? mvHi : jet[1];
    if (avgLo > avgHi) throw new Error(`Disjoint enclosures`);
    const v1 = iMul(nextDown(tb-ta), nextUp(tb-ta), nextDown(sb-sa), nextUp(sb-sa));
    const vol = iMul(v1[0], v1[1], nextDown(pb-pa), nextUp(pb-pa));
    const val = iMul(vol[0], vol[1], avgLo, avgHi);
    return { ta, tb, sa, sb, pa, pb, lo: val[0], hi: val[1], w: nextUp(val[1]-val[0]), et, es, ep };
  }
  function pushOrBisect(ta, tb, sa, sb, pa, pb) {
    const box = encloseBox(ta, tb, sa, sb, pa, pb);
    if (box) { heap.push(box); sumW += box.w; return; }
    const dt = tb-ta, ds = sb-sa, dp = pb-pa;
    if (dt >= ds && dt >= dp) {
      const tm = 0.5*(ta+tb); pushOrBisect(ta, tm, sa, sb, pa, pb); pushOrBisect(tm, tb, sa, sb, pa, pb);
    } else if (ds >= dp) {
      const sm = 0.5*(sa+sb); pushOrBisect(ta, tb, sa, sm, pa, pb); pushOrBisect(ta, tb, sm, sb, pa, pb);
    } else {
      const pm = 0.5*(pa+pb); pushOrBisect(ta, tb, sa, sb, pa, pm); pushOrBisect(ta, tb, sa, sb, pm, pb);
    }
  }
  for (let i = 0; i < tauEdges.length - 1; i++)
    for (let j = 0; j < sEdges.length - 1; j++)
      for (let k = 0; k < psiEdges.length - 1; k++)
        pushOrBisect(tauEdges[i], tauEdges[i+1], sEdges[j], sEdges[j+1], psiEdges[k], psiEdges[k+1]);

  const targetRawW = 2.0 * targetHalf * Ziv[0];
  while (heap.size < maxBoxes && sumW > targetRawW) {
    const b = heap.pop(); sumW -= b.w;
    if (b.et >= b.es && b.et >= b.ep) {
      const tm = 0.5*(b.ta+b.tb); pushOrBisect(b.ta, tm, b.sa, b.sb, b.pa, b.pb); pushOrBisect(tm, b.tb, b.sa, b.sb, b.pa, b.pb);
    } else if (b.es >= b.ep) {
      const sm = 0.5*(b.sa+b.sb); pushOrBisect(b.ta, b.tb, b.sa, sm, b.pa, b.pb); pushOrBisect(b.ta, b.tb, sm, b.sb, b.pa, b.pb);
    } else {
      const pm = 0.5*(b.pa+b.pb); pushOrBisect(b.ta, b.tb, b.sa, b.sb, b.pa, pm); pushOrBisect(b.ta, b.tb, b.sa, b.sb, pm, b.pb);
    }
  }
  let rawLo = 0.0, rawHi = 0.0;
  for (const b of heap.a) { rawLo = nextDown(rawLo + b.lo); rawHi = nextUp(rawHi + b.hi); }
  const coreIV = iMul(rawLo, rawHi, ...iInv(Ziv[0], Ziv[1]));
  const erNormHi = iSqrt(...v3iNormSq(erIV))[1];
  const shellProj = nextUp(erNormHi * shellBound);
  return {
    boxes: heap.size,
    total_enclosure: [nextDown(coreIV[0] - shellProj), nextUp(coreIV[1] + shellProj)],
    shell_bound: shellProj,
  };
}

function runTopology(key, maxBoxesSelf, maxBoxesOther, targetHalf) {
  const tStart = performance.now();
  const topo = TOPOLOGIES[key];
  const asIV = ivRat(topo.aStar[0], topo.aStar[1]);
  const sCutNum = 125, sCutDen = 128; // 0.9765625 -> shell bound < 1e-6!
  const sCutF = sCutNum / sCutDen;
  const Ziv = encloseZ(100000);
  const compCerts = topo.components.map(c => certifyCompGeometry(c, asIV, sCutNum, sCutDen, Ziv, 256));
  const totalLen = compCerts.reduce((acc, c) => iAdd(acc[0], acc[1], c.length_enclosure[0], c.length_enclosure[1]), [0, 0]);

  function evalPoint(thNum, thDen) {
    const t0IV = iMul(PI_LO, PI_HI, ...ivRat(topo.t0[0], topo.t0[1]));
    const th0IV = iMul(PI_LO, PI_HI, ...ivRat(thNum, thDen));
    const { C, N, B } = topo.components[0].frameIV(t0IV[0], t0IV[1]);
    const erIV = v3iAdd(v3iSmul(iCos(th0IV[0], th0IV[1]), N), v3iSmul(iSin(th0IV[0], th0IV[1]), B));
    const yIV = v3iAdd(C, v3iSmul(asIV, erIV));
    const yJ = [jConst(...yIV[0]), jConst(...yIV[1]), jConst(...yIV[2])];
    const erJ = [jConst(...erIV[0]), jConst(...erIV[1]), jConst(...erIV[2])];
    const t0Mid = 0.5*(t0IV[0]+t0IV[1]), th0Mid = 0.5*(th0IV[0]+th0IV[1]);
    let tot = [0.0, 0.0];
    let totalBoxes = 0;
    for (let idx = 0; idx < topo.components.length; idx++) {
      const res = encloseComponentAtPoint(
        topo.components[idx], asIV, idx === 0 ? t0Mid : 0.0, idx === 0 ? th0Mid : 0.0,
        yIV, erIV, yJ, erJ, Ziv, compCerts[idx].shell_norm_bound, sCutF,
        idx === 0 ? targetHalf : targetHalf * 0.25,
        idx === 0 ? maxBoxesSelf : maxBoxesOther, idx === 0
      );
      tot = iAdd(tot[0], tot[1], res.total_enclosure[0], res.total_enclosure[1]);
      totalBoxes += res.boxes;
    }
    return { enclosure: tot, boxes: totalBoxes };
  }

  const plus = evalPoint(topo.th0[0], topo.th0[1]);
  const minus = evalPoint(topo.th0[0] + topo.th0[1], topo.th0[1]);
  // Note: radialUnit(t, th + pi) = -radialUnit(t, th), so <e_r, v(y+) - v(y-)> = plus + minus!
  const strain = iAdd(plus.enclosure[0], plus.enclosure[1], minus.enclosure[0], minus.enclosure[1]);
  const excludesZero = !(strain[0] <= 0.0 && 0.0 <= strain[1]);
  const absStrainLo = excludesZero ? Math.min(Math.abs(strain[0]), Math.abs(strain[1])) : 0.0;
  const absStrainHi = Math.max(Math.abs(strain[0]), Math.abs(strain[1]));
  // Dimensionless obstruction norm with L = R0 = 1 and with L = total centerline length
  const normLen = iMul(totalLen[0], totalLen[1], absStrainLo, absStrainHi);
  return {
    key,
    label: topo.label,
    aStar: `${topo.aStar[0]}/${topo.aStar[1]}`,
    components: topo.components.length,
    t0_over_pi: `${topo.t0[0]}/${topo.t0[1]}`,
    th0_over_pi: `${topo.th0[0]}/${topo.th0[1]}`,
    J_min_lower: Math.min(...compCerts.map(c => c.J_min_lower)),
    max_shell_bound: Math.max(...compCerts.map(c => c.shell_norm_bound)),
    total_length_enclosure: totalLen,
    plus_enclosure: plus.enclosure,
    minus_enclosure: minus.enclosure,
    strain_enclosure: strain,
    strain_midpoint: 0.5 * (strain[0] + strain[1]),
    strain_halfwidth: nextUp(0.5 * nextUp(strain[1] - strain[0])),
    dimensionless_norm_R0: [absStrainLo, absStrainHi],
    dimensionless_norm_L: normLen,
    excludes_zero: excludesZero,
    verdict: excludesZero ? "OBSTRUCTED" : "INCONCLUSIVE",
    boxes_total: plus.boxes + minus.boxes,
    elapsed_s: Number(((performance.now() - tStart) / 1000).toFixed(2)),
  };
}

if (Deno.args[0] === "--topo") {
  const key = Deno.args[1];
  const maxSelf = Number(Deno.args[2] || 300000);
  const maxOther = Number(Deno.args[3] || 30000);
  const targetHalf = Number(Deno.args[4] || 0.008);
  console.log(JSON.stringify(runTopology(key, maxSelf, maxOther, targetHalf)));
  Deno.exit(0);
}

const tAll = performance.now();
const scriptPath = new URL(import.meta.url).pathname.replace(/^\/([A-Za-z]:)/, "$1");
const jobs = [
  ["unknotted_ring", 450000, 10000, 0.001],
  ["T_2_3",          300000, 10000, 0.015],
  ["T_3_2",          300000, 10000, 0.015],
  ["T_2_5",          350000, 10000, 0.015],
  ["T_5_2",          350000, 10000, 0.015],
  ["T_3_4",          350000, 10000, 0.015],
  ["hopf_link",      350000, 30000, 0.010],
  ["borromean_rings",350000, 30000, 0.010],
];

const results = await Promise.all(jobs.map(async ([key, ms, mo, th]) => {
  const cmd = new Deno.Command(Deno.execPath(), {
    args: ["run", scriptPath, "--topo", key, String(ms), String(mo), String(th)],
    stdout: "piped", stderr: "piped",
  });
  const { code, stdout, stderr } = await cmd.output();
  if (code !== 0) throw new Error(`${key} failed (${code}): ${new TextDecoder().decode(stderr)}`);
  return JSON.parse(new TextDecoder().decode(stdout));
}));

const out = {
  backend: `Deno ${Deno.version.deno} (V8 ${Deno.version.v8}) outward-rounded IEEE-754 binary64 interval arithmetic + Jet AD`,
  s_cut: "125/128",
  total_elapsed_s: Number(((performance.now() - tAll) / 1000).toFixed(2)),
  policy: "OBSTRUCTED assigned strictly when antipodal strain interval excludes 0; no universal inference from finite examples.",
  results,
};
console.log(JSON.stringify(out, null, 2));
