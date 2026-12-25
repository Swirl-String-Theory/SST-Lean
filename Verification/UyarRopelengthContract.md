# Normal-tube injectivity & ropelength boundary contract · v1 (Uyar, Dec 2026)

This contract defines the separate geometric normal-tube injectivity
certificates for the Ruban trefoil $T(2,3)$ and Ruban cinquefoil $T(2,5)$
informed by Ali Uyar, *A linear upper bound for ropelength: Packing spherical
diagrams by folding the boundaries of disks*
([aliuyar.dev/math/diao-linear-ropelength](https://www.aliuyar.dev/math/diao-linear-ropelength/),
20 December 2026).

- **Pinned PDF SHA-256:** `2606dccc60214cff7fa8c6260e88abc906ac6a986291a84625c537870c201951`
- **Independent rebuild status of Uyar's Lean 4.37.0 repository:**
  `UYAR_REBUILD = NOT_RUN` (the author's public Lean 4.37.0 / Mathlib codebase
  was **not** rebuilt or kernel-checked in this workspace; this contract makes
  no claim of independent verification of Uyar's theorem).
- **Lean verification module:** [RubanCinquefoilTubularCertificate.lean](RubanCinquefoilTubularCertificate.lean)
- **Standalone Python certifier:** [ruban_tube_injectivity_certifier.py](ruban_tube_injectivity_certifier.py)
- **G6 regression suite:** [test_ruban_tube_injectivity.py](test_ruban_tube_injectivity.py)
- **Separate JSON certificates:**
  - Trefoil $T(2,3)$: `Integration/RubanTrefoilTubeCertificate.json`
  - Cinquefoil $T(2,5)$: `Integration/RubanCinquefoilTubeCertificate.json`

## Governing normal-tube injectivity criteria

Following Uyar §1 and Lemma 6.1 (embedded normal-tube radius $\tau(\gamma)$)
together with Federer metric reach (`SST.FiniteCore.HasReachAtLeast`), a smooth
or discrete closed centerline $\gamma : S^1 \to \mathbb{R}^3$ admits an
embedded normal vortex tube of open radius $a > 0$ if and only if the normal
tubular map

$$\Phi(t, u, v) = \gamma(t) + u\,N(t) + v\,B(t)$$

is globally injective on $S^1 \times D_a$, where $D_a = \{(u,v) : u^2 + v^2 < a^2\}$
and $(T(t), N(t), B(t))$ is an orthonormal framing with $N(t), B(t) \perp T(t)$.

Every seed and prescribed core radius $a > 0$ MUST be evaluated separately on
two distinct geometric obstructions:

1. **Local normal-tube obstruction (curvature & Jacobian):**
   - Local curvature bound $\kappa_{\max} a < 1$, equivalently
     $a < r_{\mathrm{loc}} := 1 / \kappa_{\max}$.
   - Strict positivity of the longitudinal tubular Jacobian
     $J(t, u, v) = \langle T(t), \partial_t \Phi(t, u, v) \rangle > 0$ on
     $\overline{D}_a$ (or $1 - a \kappa_i > 0$ on discrete polylines).
   - Non-crossing of adjacent discrete normal planes.
2. **Nonlocal far-arc obstruction (self-approach & normal-disk overlap):**
   - Doubly-critical self-distance bound outside the local arc window
     $d_{\mathrm{arc}}(s_1, s_2) \ge s_{\mathrm{loc}}$:
     $$a < \frac{1}{2} d_{\mathrm{dcsd}}(\gamma),$$
     corrected conservatively by the polygonal chord error $-h_{\max}/2$ for
     discrete seeds.
   - Direct normal-disk overlap search: for every candidate far-arc pair
     $(i, j)$, compute the exact minimum-radius intersection point
     $P_* = \gamma_i + u_i N_i + v_i B_i = \gamma_j + u_j N_j + v_j B_j$ of the
     two normal planes. If $\max(\|(u_i, v_i)\|, \|(u_j, v_j)\|) < a$, the pair
     constitutes a concrete geometric overlap witness.

## Hard overlap-rejection rule

Any demonstrated overlap witness $(t_1, u_1, v_1) \ne (t_2, u_2, v_2)$ with
$\|(u_k, v_k)\| < a$ and $\Phi(t_1, u_1, v_1) = \Phi(t_2, u_2, v_2)$ strictly
**rejects** that seed at core radius $a$ as an embedded vortex tube
(`REJECTED_OVERLAP`).

In particular, for every torus knot $T(2, q)$ with odd meridional winding $q$
(covering both the Ruban trefoil $T(2,3)$ and Ruban cinquefoil $T(2,5)$) at
torus aspect ratio $b = 77/500 = 0.154$ and $R_0 = 1$:

- At $t_1 = 0$ and $t_2 = \pi$,
  $C(0) = (1 + b, 0, 0)$ with $N(0) = (1, 0, 0)$ and
  $C(\pi) = (1 - b, 0, 0)$ with $N(\pi) = (-1, 0, 0)$.
- The point $P_* = (1, 0, 0)$ satisfies
  $\Phi(0, -b, 0) = P_* = \Phi(\pi, -b, 0)$ with $\|-b\| = b = 0.154$.
- Every point on $C$ has distance at least $b = 0.154$ from $P_*$, so $C(0)$
  and $C(\pi)$ are two distinct global nearest points to $P_*$.
- Consequently, **every core radius $a > 0.154$** — including the `A047`
  Gaussian baseline $\sigma = 0.42$ — has a kernel-verified normal-tube overlap
  and **cannot** be certified as an embedded vortex tube on either $T(2,3)$ or
  $T(2,5)$.

## Certified radii in `SST-Lean` (separate per topology)

| Topology | Centerline parameters | Certified Lean Federer reach $\rho_{\mathrm{Lean}}$ | Certified Lean injective radius $a_{\mathrm{Lean}}$ | Exact analytic reach ceiling ($b$) |
|---|---|---|---|---|
| Ruban trefoil $T(2,3)$ | $R_0 = 1, b = 77/500$ | $0.140385$ (`SST.FiniteCore.rubanReach_ge_certifiedRadius`) | Any $a < 0.140385$ (`RubanEmbeddedTubularCertificate`) | $\le 0.154$ (`T23_reach_not_above_b`) |
| Ruban cinquefoil $T(2,5)$ | $R_0 = 1, b = 77/500$ | $1/20 = 0.05$ (`T25_reach_ge_certifiedRadius`) | $1/20 = 0.05$ (`T25_tubularMap_injective_certified`, doubling `1/40`) | $\le 0.154$ (`T25_reach_not_above_b`) |

## Epistemic non-promotion boundary

Uyar's existential theorem ($\operatorname{Rop}(K) \le C\,\operatorname{cr}(K)$
for every nontrivial tame knot $K$ with uniform positive tube thickness) is an
existence upper bound over ambient isotopy classes. It does **not**:

1. Certify any specific Ruban trefoil or cinquefoil seed or prescribed core
   radius $a$;
2. Establish that any Ruban seed is a Biot–Savart or Euler energy minimum;
3. Select or certify any integer twist sector $m$ or helicity sector.

This non-promotion boundary is formally proved in
`RubanCinquefoilTubularCertificate.lean`
(`uyarLinearBound_does_not_certify_seed_or_energy_or_twist`).
