import SST.Gravity.SwirlGradientPotential
import SST.Constants.CanonV0836

/-!
# SST_T086 (Part 2): Weak-Field / Low-Velocity Newtonian Limit of the Optical Action, Equations of Motion & Mechanical Conservation

Connects `SST_T085` weak-field optical metrics and `SST_T086` swirl-gradient potentials to
classical Newtonian mechanics:

1. **Certified weak-field / low-velocity expansion of the optical test-particle Lagrangian:**
   `L_opt(m, c, Φ, v) = -m c² √(1 + 2 Φ / c² - (v / c)²)` reduces to `-m c² + (½ m v² - m Φ)`
   with exact post-Newtonian remainder `(m c² / 2) u² / (1 + √(1 - u))²` (`u = (v/c)² - 2 Φ / c²`),
   satisfying the uniform bound `0 ≤ R_PN ≤ (2 / 9) m c² u²` on `|u| ≤ 3/4` and reducing identically
   to `-m c² swirlClock v c` at `Φ = 0` (`T004`).
2. **Newtonian equation of motion `x''(t) = -∇Φ(x(t))` & conservation laws:**
   proves exact mechanical energy conservation `d/dt (½ m ‖x'‖² + m Φ(x)) = 0` along any `C²`
   Newtonian trajectory and exact specific angular-momentum conservation `d/dt (x × x') = 0` in
   any central potential `∇Φ(x) = f(‖x‖) x`.
3. **Provenance guard (`T033`) and 7-component SI dimensional audit (`T001`).**
-/

namespace SST.Gravity

open MeasureTheory Set
open SST.FiniteCore
open scoped InnerProductSpace

noncomputable section

/-- Weak-field optical/relativistic test-particle Lagrangian `L_opt = -m c² √(1 + 2 Φ / c² - v²/c²)`. -/
def opticalActionLagrangian (m c Φ v : ℝ) : ℝ :=
  -(m * c ^ 2) * Real.sqrt (1 + 2 * Φ / c ^ 2 - (v / c) ^ 2)

/-- Classical Newtonian test-particle Lagrangian `L_N = ½ m v² - m Φ`. -/
def newtonianLagrangian (m Φ v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * v ^ 2 - m * Φ

/-- **Weak-field / low-velocity Newtonian action limit & certified post-Newtonian remainder (`SST_T086` / `T004` / `T085`):**
For `m > 0`, `c > 0`, and dimensionless post-Newtonian parameter `u = (v / c)² - 2 Φ / c² ≤ 1`:
1. At `Φ = 0`, `opticalActionLagrangian m c 0 v = -(m * c²) * swirlClock v c`;
2. Exact post-Newtonian remainder:
   `opticalActionLagrangian m c Φ v - (-m c² + newtonianLagrangian m Φ v) = (m c² / 2) u² / (1 + √(1 - u))² ≥ 0`;
3. Uniform certified PN error bound on `u ≤ 3 / 4`:
   `opticalActionLagrangian m c Φ v - (-m c² + newtonianLagrangian m Φ v) ≤ (2 / 9) m c² u²`. -/
theorem opticalLagrangian_newtonian_limit_and_pn_remainder
    {m c Φ v : ℝ} (hm : 0 < m) (hc : 0 < c) (hu : (v / c) ^ 2 - 2 * Φ / c ^ 2 ≤ 1) :
    let u := (v / c) ^ 2 - 2 * Φ / c ^ 2
    let S := Real.sqrt (1 - u)
    opticalActionLagrangian m c 0 v = -(m * c ^ 2) * swirlClock v c ∧
    opticalActionLagrangian m c Φ v - (-(m * c ^ 2) + newtonianLagrangian m Φ v) =
      (m * c ^ 2 / 2) * u ^ 2 / (1 + S) ^ 2 ∧
    0 ≤ opticalActionLagrangian m c Φ v - (-(m * c ^ 2) + newtonianLagrangian m Φ v) ∧
    (u ≤ 3 / 4 →
      opticalActionLagrangian m c Φ v - (-(m * c ^ 2) + newtonianLagrangian m Φ v) ≤
        (2 / 9 : ℝ) * m * c ^ 2 * u ^ 2) := by
  intro u S
  have h1mu : 0 ≤ 1 - u := sub_nonneg.mpr hu
  have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = 1 - u := Real.sq_sqrt h1mu
  have h1pS : 1 + S ≠ 0 := by linarith
  have hArg : 1 + 2 * Φ / c ^ 2 - (v / c) ^ 2 = 1 - u := by dsimp only [u]; ring
  have hZero : opticalActionLagrangian m c 0 v = -(m * c ^ 2) * swirlClock v c := by
    unfold opticalActionLagrangian swirlClock; simp
  have hDiff : opticalActionLagrangian m c Φ v - (-(m * c ^ 2) + newtonianLagrangian m Φ v) =
      (m * c ^ 2 / 2) * u ^ 2 / (1 + S) ^ 2 := by
    unfold opticalActionLagrangian newtonianLagrangian
    rw [hArg]
    change -(m * c ^ 2) * S - (-(m * c ^ 2) + ((1 / 2 : ℝ) * m * v ^ 2 - m * Φ)) =
      (m * c ^ 2 / 2) * u ^ 2 / (1 + S) ^ 2
    have hNewt : (1 / 2 : ℝ) * m * v ^ 2 - m * Φ = (m * c ^ 2 / 2) * u := by
      dsimp only [u]; field_simp [hc.ne']
    rw [hNewt]
    have huEq : u = (1 - S) * (1 + S) := by nlinarith [hSsq]
    rw [huEq]
    field_simp [h1pS]
    ring
  have hNonneg : 0 ≤ opticalActionLagrangian m c Φ v - (-(m * c ^ 2) + newtonianLagrangian m Φ v) := by
    rw [hDiff]; positivity
  refine ⟨hZero, hDiff, hNonneg, ?_⟩
  intro hu34
  rw [hDiff]
  have hSge : (1 / 2 : ℝ) ≤ S := by
    have : (1 / 2 : ℝ) ^ 2 ≤ 1 - u := by linarith
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - u) := Real.sqrt_le_sqrt this
  have hDenGe : (9 / 4 : ℝ) ≤ (1 + S) ^ 2 := by nlinarith [sq_nonneg (S - 1 / 2)]
  have hNumNonneg : 0 ≤ (m * c ^ 2 / 2) * u ^ 2 := by positivity
  calc
    (m * c ^ 2 / 2) * u ^ 2 / (1 + S) ^ 2
        ≤ (m * c ^ 2 / 2) * u ^ 2 / (9 / 4 : ℝ) :=
          div_le_div_of_nonneg_left hNumNonneg (by norm_num) hDenGe
    _ = (2 / 9 : ℝ) * m * c ^ 2 * u ^ 2 := by ring

/-- Classical mechanical energy `E(x, v) = ½ m ‖v‖² + m Φ(x)` of a particle in potential `Φ`. -/
def newtonianEnergy (m : ℝ) (Φ : EulerSpace3 → ℝ) (x v : EulerSpace3) : ℝ :=
  (1 / 2 : ℝ) * m * ‖v‖ ^ 2 + m * Φ x

/-- Specific orbital angular momentum `ℓ = x × v` on `EulerSpace3`. -/
def specificAngularMomentum (x v : EulerSpace3) : EulerSpace3 :=
  euclidCross x v

/-- **Newtonian motion `x'' = -∇Φ(x)` conserves total mechanical energy & central-force angular momentum (`SST_T086`):**
Along any trajectory `x : ℝ → EulerSpace3` with velocity `v = x'` and acceleration `a = v'` obeying
`a(t) = -gradΦ(x(t))` (where `HasFDerivAt Φ (innerSL ℝ (gradΦ (x t))) (x t)`):
1. Pointwise energy derivative vanishes: `HasDerivAt (fun t => newtonianEnergy m Φ (x t) (v t)) 0 t`;
2. If the potential is central (`gradΦ(x t) = f(t) • x t`), then
   `HasDerivAt (fun t => specificAngularMomentum (x t) (v t)) 0 t`. -/
theorem newtonianMotion_conserves_energy_and_angularMomentum
    (m : ℝ) (Φ : EulerSpace3 → ℝ) (gradΦ : EulerSpace3 → EulerSpace3)
    (x v a : ℝ → EulerSpace3) (t : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t)
    (hGrad : HasFDerivAt Φ (innerSL ℝ (gradΦ (x t))) (x t))
    (hEOM : a t = -gradΦ (x t)) :
    HasDerivAt (fun s => newtonianEnergy m Φ (x s) (v s)) 0 t ∧
    (∀ f : ℝ, gradΦ (x t) = f • x t →
      HasDerivAt (fun s => specificAngularMomentum (x s) (v s)) 0 t) := by
  constructor
  · have hKin : HasDerivAt (fun s => (1 / 2 : ℝ) * m * ‖v s‖ ^ 2) (m * ⟪v t, a t⟫_ℝ) t := by
      have hSq : HasDerivAt (fun s => ‖v s‖ ^ 2) (⟪v t, a t⟫_ℝ + ⟪v t, a t⟫_ℝ) t := by
        simpa [real_inner_self_eq_norm_sq, real_inner_comm] using hv.inner ℝ hv
      refine (hSq.const_mul ((1 / 2 : ℝ) * m)).congr_deriv ?_; ring
    have hPot : HasDerivAt (fun s => m * Φ (x s)) (m * ⟪gradΦ (x t), v t⟫_ℝ) t := by
      have hComp := hGrad.comp_hasDerivAt t hx
      simpa [innerSL_apply_apply] using hComp.const_mul m
    refine (hKin.fun_add hPot).congr_deriv ?_
    rw [hEOM, inner_neg_right, real_inner_comm (gradΦ (x t)) (v t)]
    ring
  · intro f hCentral
    have hCoord (i : Fin 3) :
        HasDerivAt (fun s => x s i) (v t i) t ∧ HasDerivAt (fun s => v s i) (a t i) t :=
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx,
       (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hv⟩
    have hCompDeriv (i j : Fin 3) :
        HasDerivAt (fun s => x s i * v s j - x s j * v s i)
          (x t i * a t j - x t j * a t i) t := by
      have h1 := (hCoord i).1.fun_mul (hCoord j).2
      have h2 := (hCoord j).1.fun_mul (hCoord i).2
      refine (h1.fun_sub h2).congr_deriv ?_; ring
    have hCrossZero (i j : Fin 3) : x t i * a t j - x t j * a t i = 0 := by
      rw [hEOM, hCentral]
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hPi : HasDerivAt (fun s => fun k : Fin 3 => specificAngularMomentum (x s) (v s) k) 0 t := by
      rw [hasDerivAt_pi]
      intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · simpa [specificAngularMomentum, euclidCross, Helicity.fromCoordinates, crossProduct,
          hCrossZero 1 2] using hCompDeriv 1 2
      · simpa [specificAngularMomentum, euclidCross, Helicity.fromCoordinates, crossProduct,
          hCrossZero 2 0] using hCompDeriv 2 0
      · simpa [specificAngularMomentum, euclidCross, Helicity.fromCoordinates, crossProduct,
          hCrossZero 0 1] using hCompDeriv 0 1
    have hEquiv := ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hPi
    have hFun : (⇑(EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun s k => specificAngularMomentum (x s) (v s) k) =
        fun s => specificAngularMomentum (x s) (v s) := by
      funext s; ext k; rfl
    simpa [ContinuousLinearMap.map_zero, hFun] using hEquiv

/-- Provenance guard (`T033`): Poisson gravity closure and weak-field optical limit remain
conditional on deriving a monopole-bearing source law beyond compact incompressible Euler stress. -/
theorem swirlGravityNewtonian_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified :=
  independent_provenance_not_verified_while_unresolved

/-- 7-component SI dimensional audit (`T001`) for gravitational potential, acceleration,
SST-73 stress double divergence, coupling `λ`, and equal dimensions of `δp_swirl` vs. `δρ_E`. -/
theorem swirlGravityNewtonian_si_dimensions :
    let dLen : SIDimension := ⟨⟨0, 1, 0⟩, 0, 0, 0, 0⟩
    let dTime : SIDimension := ⟨⟨0, 0, 1⟩, 0, 0, 0, 0⟩
    let dMass : SIDimension := ⟨⟨1, 0, 0⟩, 0, 0, 0, 0⟩
    let dG : SIDimension := CanonV0836.dimensionOf .gravitation
    let dVel : SIDimension := dLen / dTime
    let dDens : SIDimension := dMass / dLen ^ (3 : ℕ)
    let dStress : SIDimension := dDens * dVel ^ (2 : ℕ)
    let dPhi : SIDimension := dG * dMass / dLen
    dPhi = dVel ^ (2 : ℕ) ∧
    dPhi / dLen = dLen / dTime ^ (2 : ℕ) ∧
    (dLen ^ (3 : ℕ) / dMass) * (dStress / dLen ^ (2 : ℕ)) = dPhi / dLen ^ (2 : ℕ) ∧
    dStress = ⟨⟨1, -1, -2⟩, 0, 0, 0, 0⟩ := by
  decide

end
end SST.Gravity
