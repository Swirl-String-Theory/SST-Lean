import SST.FiniteCore.RelativeEquilibrium
import SST.FiniteCore.RubanFiniteCoreProfile

/-!
# RC10 P1A: Generalized Antipodal Normal-Strain Obstruction

Extracts the P1 antipodal normal-strain obstruction into reusable, geometry-agnostic
machinery with an explicit four-layer separation:

1. **Layer 1 (Pure `SE(3)` rigid-motion cancellation):** Zero geometry hypotheses.
   Skew-symmetry of `M.spin` cancels both `M.drift` and `M.spin` across any collinear
   pair `yPlus - yMinus = c • e`.
2. **Layer 2 (Dimensionless obstruction norm):** Scale- and dilation-invariant
   dimensionless norm `(L / |Γ|) * |⟪e, v yPlus - v yMinus⟫|`.
3. **Layer 3 (General Helmholtz & `expNegInvGlue` boundary tangency):** Curve- and
   tube-agnostic proof that global T064 pressure closedness forces boundary tangency
   for any smooth divergence-free `v` with `curl v = ω` and local profile
   `ω = (C * expNegInvGlue (1 - ξ)) • V`.
4. **Layer 4 (Kernel vs. external interval evidence separation):** Explicit record
   separating Lean kernel-verified conditional implications from externally validated
   interval enclosures.

Candidate registry proposal only (no `SST_T…` ID allocated here).
-/

namespace SST.Verification.AntipodalObstruction

open FiniteCore Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

private def axis (i : Fin 3) : E := EuclideanSpace.single i 1

private theorem axis_coord (i j : Fin 3) : axis i j = if i = j then 1 else 0 := by
  simp [axis, eq_comm]

private theorem inner_axis_right (v : E) (i : Fin 3) : ⟪v, axis i⟫_ℝ = v i := by
  simp [axis, EuclideanSpace.inner_single_right]

/-! ### Layer 1: Pure `SE(3)` rigid-motion cancellation (geometry-free) -/

/-- Every `EulerRigidMotion` has a skew-symmetric infinitesimal generator `M.spin`. -/
theorem spin_skew (M : EulerRigidMotion) (x y : E) :
    ⟪M.spin x, y⟫_ℝ + ⟪x, M.spin y⟫_ℝ = 0 := by
  let f : ℝ → E := fun t => M.rotation t x
  let g : ℝ → E := fun t => M.rotation t y
  have hf : HasDerivAt f (M.rotation 0 (M.spin x)) 0 := by
    have h1 := (M.rotation_deriv 0).clm_apply (hasDerivAt_const (0 : ℝ) x)
    simpa [f, ContinuousLinearMap.comp_apply] using h1
  have hg : HasDerivAt g (M.rotation 0 (M.spin y)) 0 := by
    have h1 := (M.rotation_deriv 0).clm_apply (hasDerivAt_const (0 : ℝ) y)
    simpa [g, ContinuousLinearMap.comp_apply] using h1
  have hfg : HasDerivAt (fun t => ⟪f t, g t⟫_ℝ)
      (⟪f 0, M.rotation 0 (M.spin y)⟫_ℝ + ⟪M.rotation 0 (M.spin x), g 0⟫_ℝ) 0 :=
    hf.inner ℝ hg
  have hconst : (fun t => ⟪f t, g t⟫_ℝ) = fun _ => ⟪x, y⟫_ℝ := by
    funext t
    exact (M.rotation t).inner_map_map x y
  have h0 : HasDerivAt (fun t => ⟪f t, g t⟫_ℝ) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const (0 : ℝ) ⟪x, y⟫_ℝ
  have heq := hfg.unique h0
  simp only [f, g, LinearIsometryEquiv.inner_map_map] at heq
  linarith

/-- Skew-symmetry annihilates every diagonal quadratic form `⟪e, M.spin e⟫`. -/
theorem spin_diag_zero (M : EulerRigidMotion) (e : E) :
    ⟪e, M.spin e⟫_ℝ = 0 := by
  have hsk := spin_skew M e e
  have hc : ⟪e, M.spin e⟫_ℝ = ⟪M.spin e, e⟫_ℝ := real_inner_comm _ _
  linarith

/-- **Pure `SE(3)` rigid-motion cancellation (geometry-free):**
Whenever `yPlus - yMinus = c • e` is collinear with `e`, tangency of the relative
velocity `v - M.drift - M.spin` along `e` at both points forces the normal velocity
difference `⟪e, v yPlus - v yMinus⟫` to vanish for every `EulerRigidMotion`. -/
theorem antipodal_rigidMotion_cancellation (M : EulerRigidMotion) (v : E → E)
    (e yPlus yMinus : E) (c : ℝ) (hcol : yPlus - yMinus = c • e)
    (hPlus : ⟪e, v yPlus - M.drift - M.spin yPlus⟫_ℝ = 0)
    (hMinus : ⟪e, v yMinus - M.drift - M.spin yMinus⟫_ℝ = 0) :
    ⟪e, v yPlus - v yMinus⟫_ℝ = 0 := by
  have hsub : ⟪e, (v yPlus - M.drift - M.spin yPlus) -
      (v yMinus - M.drift - M.spin yMinus)⟫_ℝ = 0 := by
    rw [inner_sub_right, hPlus, hMinus, sub_self]
  have halg : (v yPlus - M.drift - M.spin yPlus) - (v yMinus - M.drift - M.spin yMinus) =
      (v yPlus - v yMinus) - M.spin (yPlus - yMinus) := by
    rw [map_sub]; abel
  rw [halg, hcol, map_smul, inner_sub_right, real_inner_smul_right,
    spin_diag_zero M e, mul_zero, sub_zero] at hsub
  exact hsub

/-! ### Layer 2: Dimensionless obstruction norm -/

/-- Antipodal normal-strain functional `⟪e, v(y₊) - v(y₋)⟫`. -/
def antipodalStrain (v : E → E) (e yPlus yMinus : E) : ℝ :=
  ⟪e, v yPlus - v yMinus⟫_ℝ

/-- Dimensionless obstruction norm `N = (L / |Γ|) * |⟪e, v(y₊) - v(y₋)⟫|` for
circulation scale `Γ`, length scale `L`, and unit normal `e`. -/
def dimensionlessObstructionNorm (v : E → E) (Γ L : ℝ) (e yPlus yMinus : E) : ℝ :=
  (L / |Γ|) * |antipodalStrain v e yPlus yMinus|

theorem dimensionlessObstructionNorm_nonneg (v : E → E) (Γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (e yPlus yMinus : E) :
    0 ≤ dimensionlessObstructionNorm v Γ L e yPlus yMinus :=
  mul_nonneg (div_nonneg hL (abs_nonneg Γ)) (abs_nonneg _)

/-- Circulation scale invariance: scaling `(v, Γ) ↦ (r • v, r * Γ)` (`r ≠ 0`)
preserves `dimensionlessObstructionNorm`. -/
theorem dimensionlessObstructionNorm_scale_invariant (v : E → E) {Γ r : ℝ}
    (hr : r ≠ 0) (L : ℝ) (e yPlus yMinus : E) :
    dimensionlessObstructionNorm (r • v) (r * Γ) L e yPlus yMinus =
      dimensionlessObstructionNorm v Γ L e yPlus yMinus := by
  unfold dimensionlessObstructionNorm antipodalStrain
  simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_right, abs_mul]
  have hr_abs : |r| ≠ 0 := abs_ne_zero.mpr hr
  field_simp [hr_abs]

/-- Circulation-preserving spatial homothety invariance: scaling
`v_s(y) = s⁻¹ • v(s⁻¹ • y)`, `(y₊, y₋) ↦ (s • y₊, s • y₋)`, `L ↦ s * L` (`s > 0`)
preserves `dimensionlessObstructionNorm`. -/
theorem dimensionlessObstructionNorm_homothety_invariant (v : E → E) (Γ L : ℝ) {s : ℝ}
    (hs : 0 < s) (e yPlus yMinus : E) :
    dimensionlessObstructionNorm (fun y => s⁻¹ • v (s⁻¹ • y)) Γ (s * L) e
        (s • yPlus) (s • yMinus) =
      dimensionlessObstructionNorm v Γ L e yPlus yMinus := by
  unfold dimensionlessObstructionNorm antipodalStrain
  dsimp only
  have hs0 : s ≠ 0 := hs.ne'
  have h1 : s⁻¹ • (s • yPlus) = yPlus := inv_smul_smul₀ hs0 yPlus
  have h2 : s⁻¹ • (s • yMinus) = yMinus := inv_smul_smul₀ hs0 yMinus
  rw [h1, h2, ← smul_sub, real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hs]
  field_simp [hs0]

/-- Strictly positive dimensionless obstruction norm implies nonzero antipodal strain. -/
theorem antipodalStrain_ne_zero_of_norm_pos {v : E → E} {Γ L : ℝ} {e yPlus yMinus : E}
    (hpos : 0 < dimensionlessObstructionNorm v Γ L e yPlus yMinus) :
    antipodalStrain v e yPlus yMinus ≠ 0 := by
  intro h0
  simp [dimensionlessObstructionNorm, h0] at hpos

/-! ### Layer 3: General Helmholtz identity and curve-agnostic boundary tangency -/

/-- Exact curl coordinates of any smooth `v : E → E`. -/
def spatialCurl (v : E → E) (y : E) : E :=
  Helicity.fromCoordinates
    ![fderiv ℝ v y (axis 1) 2 - fderiv ℝ v y (axis 2) 1,
      fderiv ℝ v y (axis 2) 0 - fderiv ℝ v y (axis 0) 2,
      fderiv ℝ v y (axis 0) 1 - fderiv ℝ v y (axis 1) 0]

private theorem fromCoordinates_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    Helicity.fromCoordinates u i = u i := rfl

private theorem antisymm_fderiv_of_curl {v omega : E → E} (y w z : E)
    (hcurl : spatialCurl v y = omega y) :
    ⟪fderiv ℝ v y z, w⟫_ℝ - ⟪fderiv ℝ v y w, z⟫_ℝ =
      -⟪omega y, ThinTube.cross w z⟫_ℝ := by
  have hexpand : ∀ u : E, u = u 0 • axis 0 + u 1 • axis 1 + u 2 • axis 2 := by
    intro u; ext i; fin_cases i <;> simp [axis_coord]
  have hJ : ∀ u : E, fderiv ℝ v y u =
      u 0 • fderiv ℝ v y (axis 0) + u 1 • fderiv ℝ v y (axis 1) +
        u 2 • fderiv ℝ v y (axis 2) := fun u => by
    conv_lhs => rw [hexpand u]
    simp only [map_add, map_smul]
  have h0 := congrArg (fun u : E => u 0) hcurl
  have h1 := congrArg (fun u : E => u 1) hcurl
  have h2 := congrArg (fun u : E => u 2) hcurl
  simp only [spatialCurl, fromCoordinates_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rw [hJ z, hJ w]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero, cross_apply_one,
    cross_apply_two]
  rw [← h0, ← h1, ← h2]
  ring

private theorem sndFDeriv_antisymm {v : E → E} (hv : ContDiff ℝ ∞ v) (y u w z : E) :
    ⟪fderiv ℝ (fderiv ℝ v) y z w, u⟫_ℝ - ⟪fderiv ℝ (fderiv ℝ v) y w z, u⟫_ℝ = 0 := by
  have hsym := (hv.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have heq : fderiv ℝ (fderiv ℝ v) y z w = fderiv ℝ (fderiv ℝ v) y w z := hsym z w
  rw [heq, sub_self]

private theorem general_pressureDerivative (M : EulerRigidMotion) {v : E → E}
    (hv : ContDiff ℝ ∞ v) (y w z : E) :
    fderiv ℝ (M.pressureForm v) y w z =
      -⟪fderiv ℝ (fderiv ℝ v) y w (v y - M.drift - M.spin y) +
          fderiv ℝ v y (fderiv ℝ v y w - M.spin w) + M.spin (fderiv ℝ v y w), z⟫_ℝ := by
  let a : E → E := M.bodyAcceleration v
  let u : E → E := fun x => v x - M.drift - M.spin x
  have hu : HasFDerivAt u (fderiv ℝ v y - M.spin) y :=
    (((hv.differentiable (by simp) y).hasFDerivAt.sub_const M.drift).sub M.spin.hasFDerivAt)
  have hDv : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) y) y :=
    ((hv.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) y).hasFDerivAt
  let La : E →L[ℝ] E :=
    ((fderiv ℝ v y).comp (fderiv ℝ v y - M.spin) + (fderiv ℝ (fderiv ℝ v) y).flip (u y)) +
      M.spin.comp (fderiv ℝ v y)
  have h1 : HasFDerivAt (fun x => fderiv ℝ v x (u x))
      ((fderiv ℝ v y).comp (fderiv ℝ v y - M.spin) + (fderiv ℝ (fderiv ℝ v) y).flip (u y)) y :=
    hDv.clm_apply hu
  have h2 : HasFDerivAt (fun x => M.spin (v x))
      (M.spin.comp (fderiv ℝ v y)) y :=
    M.spin.hasFDerivAt.comp y (hv.differentiable (by simp) y).hasFDerivAt
  have ha : HasFDerivAt a La y := h1.add h2
  have hp : HasFDerivAt (M.pressureForm v)
      (-((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp La)) y := by
    have hinner := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt (x := -a y)
    have hneg : HasFDerivAt (fun x => -a x) (-La) y := ha.neg
    have hcomp := hinner.comp y hneg
    rw [ContinuousLinearMap.comp_neg] at hcomp
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [hp.fderiv]
  simp only [La, u, neg_apply, ContinuousLinearMap.comp_apply,
    add_apply, sub_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  rw [add_comm ((fderiv ℝ v y) ((fderiv ℝ v y) w - M.spin w))]

private theorem general_algebraic_vortex_stretching (M : EulerRigidMotion)
    {v omega : E → E} (y w z : E)
    (hcurl : spatialCurl v y = omega y)
    (hdiv : rubanFiniteCore_div_x v y = 0) :
    (⟪fderiv ℝ v y (fderiv ℝ v y z), w⟫_ℝ - ⟪fderiv ℝ v y (fderiv ℝ v y w), z⟫_ℝ) -
      (⟪fderiv ℝ v y (M.spin z), w⟫_ℝ - ⟪fderiv ℝ v y (M.spin w), z⟫_ℝ) +
      (⟪M.spin (fderiv ℝ v y z), w⟫_ℝ - ⟪M.spin (fderiv ℝ v y w), z⟫_ℝ) =
      ⟪fderiv ℝ v y (omega y) - M.spin (omega y), ThinTube.cross w z⟫_ℝ := by
  have hexpand : ∀ u : E, u = u 0 • axis 0 + u 1 • axis 1 + u 2 • axis 2 := by
    intro u; ext i; fin_cases i <;> simp [axis_coord]
  have hJ : ∀ u : E, fderiv ℝ v y u =
      u 0 • fderiv ℝ v y (axis 0) + u 1 • fderiv ℝ v y (axis 1) +
        u 2 • fderiv ℝ v y (axis 2) := fun u => by
    conv_lhs => rw [hexpand u]
    simp only [map_add, map_smul]
  have hB : ∀ u : E, M.spin u =
      u 0 • M.spin (axis 0) + u 1 • M.spin (axis 1) + u 2 • M.spin (axis 2) := fun u => by
    conv_lhs => rw [hexpand u]
    simp only [map_add, map_smul]
  have hBsk (i j : Fin 3) : M.spin (axis i) j + M.spin (axis j) i = 0 := by
    have h := spin_skew M (axis i) (axis j)
    rw [inner_axis_right, real_inner_comm, inner_axis_right] at h
    exact h
  have hB00 : M.spin (axis 0) 0 = 0 := by linarith [hBsk 0 0]
  have hB11 : M.spin (axis 1) 1 = 0 := by linarith [hBsk 1 1]
  have hB22 : M.spin (axis 2) 2 = 0 := by linarith [hBsk 2 2]
  have hB10 : M.spin (axis 1) 0 = -M.spin (axis 0) 1 := by linarith [hBsk 0 1]
  have hB20 : M.spin (axis 2) 0 = -M.spin (axis 0) 2 := by linarith [hBsk 0 2]
  have hB21 : M.spin (axis 2) 1 = -M.spin (axis 1) 2 := by linarith [hBsk 1 2]
  have h0 := congrArg (fun u : E => u 0) hcurl
  have h1 := congrArg (fun u : E => u 1) hcurl
  have h2 := congrArg (fun u : E => u 2) hcurl
  simp only [spatialCurl, fromCoordinates_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hd : fderiv ℝ v y (axis 0) 0 + fderiv ℝ v y (axis 1) 1 + fderiv ℝ v y (axis 2) 2 = 0 := by
    have hdiv' := hdiv
    unfold rubanFiniteCore_div_x at hdiv'
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hdiv'
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at hdiv'
    simpa [axis] using hdiv'
  rw [hJ (fderiv ℝ v y z), hJ (fderiv ℝ v y w), hJ (M.spin z), hJ (M.spin w), hJ (omega y),
    hB (fderiv ℝ v y z), hB (fderiv ℝ v y w), hB (omega y),
    hJ z, hJ w, hB z, hB w]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero,
    cross_apply_one, cross_apply_two]
  rw [← h0, ← h1, ← h2, hB00, hB11, hB22, hB10, hB20, hB21]
  linear_combination
    -((w 1 * z 2 - w 2 * z 1) * (fderiv ℝ v y (axis 1) 2 - fderiv ℝ v y (axis 2) 1) +
      (w 2 * z 0 - w 0 * z 2) * (fderiv ℝ v y (axis 2) 0 - fderiv ℝ v y (axis 0) 2) +
      (w 0 * z 1 - w 1 * z 0) * (fderiv ℝ v y (axis 0) 1 - fderiv ℝ v y (axis 1) 0)) * hd

/-- **General Helmholtz-curl identity:** For any smooth divergence-free `v` with
`spatialCurl v = omega` and any `EulerRigidMotion`, the antisymmetric derivative of
`M.pressureForm v` equals `-⟪Dω(v - d - By) - Dv(ω) + Bω, w × z⟫`. -/
theorem general_pressureForm_antisymm_eq_helmholtz (M : EulerRigidMotion)
    {v omega : E → E} (hv : ContDiff ℝ ∞ v) (hω : ContDiff ℝ ∞ omega)
    (hcurl : ∀ x, spatialCurl v x = omega x)
    (hdiv : ∀ x, rubanFiniteCore_div_x v x = 0)
    (y w z : E) :
    fderiv ℝ (M.pressureForm v) y w z - fderiv ℝ (M.pressureForm v) y z w =
      -⟪fderiv ℝ omega y (v y - M.drift - M.spin y) -
          fderiv ℝ v y (omega y) + M.spin (omega y),
        ThinTube.cross w z⟫_ℝ := by
  let u := v y - M.drift - M.spin y
  have h1 := general_pressureDerivative M hv y w z
  have h2 := general_pressureDerivative M hv y z w
  have hsym := sndFDeriv_antisymm hv y u w z
  have hdiff_curl : HasFDerivAt (fun x => ⟪fderiv ℝ v x z, w⟫_ℝ - ⟪fderiv ℝ v x w, z⟫_ℝ)
      ((innerSL ℝ w).comp ((fderiv ℝ (fderiv ℝ v) y).flip z) -
       (innerSL ℝ z).comp ((fderiv ℝ (fderiv ℝ v) y).flip w)) y := by
    have hDv : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) y) y :=
      ((hv.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) y).hasFDerivAt
    have hz : HasFDerivAt (fun x => fderiv ℝ v x z) ((fderiv ℝ (fderiv ℝ v) y).flip z) y := by
      simpa using hDv.clm_apply (hasFDerivAt_const z y)
    have hw : HasFDerivAt (fun x => fderiv ℝ v x w) ((fderiv ℝ (fderiv ℝ v) y).flip w) y := by
      simpa using hDv.clm_apply (hasFDerivAt_const w y)
    have hiz : HasFDerivAt (fun x => ⟪fderiv ℝ v x z, w⟫_ℝ)
        ((innerSL ℝ w).comp ((fderiv ℝ (fderiv ℝ v) y).flip z)) y := by
      have hi := (innerSL ℝ w).hasFDerivAt (x := fderiv ℝ v y z)
      exact (hi.comp y hz).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    have hiw : HasFDerivAt (fun x => ⟪fderiv ℝ v x w, z⟫_ℝ)
        ((innerSL ℝ z).comp ((fderiv ℝ (fderiv ℝ v) y).flip w)) y := by
      have hi := (innerSL ℝ z).hasFDerivAt (x := fderiv ℝ v y w)
      exact (hi.comp y hw).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    exact hiz.sub hiw
  have hdiff_omega : HasFDerivAt (fun x => -⟪omega x, ThinTube.cross w z⟫_ℝ)
      (-((innerSL ℝ (ThinTube.cross w z)).comp (fderiv ℝ omega y))) y := by
    have hω' := (hω.differentiable (by simp) y).hasFDerivAt
    have hi := (innerSL ℝ (ThinTube.cross w z)).hasFDerivAt (x := omega y)
    exact ((hi.comp y hω').neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => congrArg Neg.neg (real_inner_comm _ _))
  have heq_fn : (fun x => ⟪fderiv ℝ v x z, w⟫_ℝ - ⟪fderiv ℝ v x w, z⟫_ℝ) =
      fun x => -⟪omega x, ThinTube.cross w z⟫_ℝ :=
    funext fun x => antisymm_fderiv_of_curl x w z (hcurl x)
  rw [heq_fn] at hdiff_curl
  have hder_eq := congrArg (fun L : E →L[ℝ] ℝ => L u) (hdiff_curl.unique hdiff_omega)
  simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply] at hder_eq
  have hsym_zw : ⟪w, fderiv ℝ (fderiv ℝ v) y u z⟫_ℝ = ⟪fderiv ℝ (fderiv ℝ v) y z u, w⟫_ℝ := by
    have hs := (hv.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
    rw [hs u z, real_inner_comm]
  have hsym_wz : ⟪z, fderiv ℝ (fderiv ℝ v) y u w⟫_ℝ = ⟪fderiv ℝ (fderiv ℝ v) y w u, z⟫_ℝ := by
    have hs := (hv.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
    rw [hs u w, real_inner_comm]
  rw [hsym_zw, hsym_wz] at hder_eq
  rw [real_inner_comm (fderiv ℝ omega y u) (ThinTube.cross w z)] at hder_eq
  have hstretch := general_algebraic_vortex_stretching M y w z (hcurl y) (hdiv y)
  rw [h1, h2]
  simp only [u, inner_add_left, inner_sub_left, map_sub] at hder_eq hstretch ⊢
  linarith

/-- Global T064 pressure closedness implies the steady Helmholtz equation everywhere. -/
theorem general_helmholtz_eq_zero_of_closed (M : EulerRigidMotion)
    {v omega : E → E} (hv : ContDiff ℝ ∞ v) (hω : ContDiff ℝ ∞ omega)
    (hcurl : ∀ x, spatialCurl v x = omega x)
    (hdiv : ∀ x, rubanFiniteCore_div_x v x = 0)
    (hClosed : ∀ y w z, fderiv ℝ (M.pressureForm v) y w z = fderiv ℝ (M.pressureForm v) y z w)
    (y : E) :
    fderiv ℝ omega y (v y - M.drift - M.spin y) -
      fderiv ℝ v y (omega y) + M.spin (omega y) = 0 := by
  let H := fderiv ℝ omega y (v y - M.drift - M.spin y) -
    fderiv ℝ v y (omega y) + M.spin (omega y)
  have hzero : ∀ w z : E, ⟪H, ThinTube.cross w z⟫_ℝ = 0 := by
    intro w z
    have h := general_pressureForm_antisymm_eq_helmholtz M hv hω hcurl hdiv y w z
    rw [hClosed y w z, sub_self] at h
    linarith
  have h0 := hzero (axis 1) (axis 2)
  have h1 := hzero (axis 2) (axis 0)
  have h2 := hzero (axis 0) (axis 1)
  have hc0 : ThinTube.cross (axis 1) (axis 2) = axis 0 := by
    ext i; fin_cases i <;> simp [axis_coord, cross_apply_zero, cross_apply_one, cross_apply_two]
  have hc1 : ThinTube.cross (axis 2) (axis 0) = axis 1 := by
    ext i; fin_cases i <;> simp [axis_coord, cross_apply_zero, cross_apply_one, cross_apply_two]
  have hc2 : ThinTube.cross (axis 0) (axis 1) = axis 2 := by
    ext i; fin_cases i <;> simp [axis_coord, cross_apply_zero, cross_apply_one, cross_apply_two]
  rw [hc0, inner_axis_right] at h0
  rw [hc1, inner_axis_right] at h1
  rw [hc2, inner_axis_right] at h2
  ext i; fin_cases i <;> assumption

private theorem deriv_rubanFiniteCoreRho_of_lt_one {ξ : ℝ} (hξ : ξ < 1) :
    HasDerivAt rubanFiniteCoreRho (-(1 - ξ) ^ (-2 : ℤ) * rubanFiniteCoreRho ξ) ξ := by
  have hpos : 0 < 1 - ξ := sub_pos.mpr hξ
  have hexp (x : ℝ) (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
    unfold expNegInvGlue; simp [not_le.mpr hx]
  have hev : rubanFiniteCoreRho =ᶠ[nhds ξ] fun s => Real.exp (-(1 - s)⁻¹) := by
    filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs
    exact hexp (1 - s) (sub_pos.mpr hs)
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) ξ := by
    simpa using (hasDerivAt_id' ξ).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => -(1 - s)⁻¹) (-((1 - ξ) ^ 2)⁻¹) ξ := by
    refine (h1.inv hpos.ne').neg.congr_deriv ?_
    field_simp [hpos.ne']
  refine (h2.exp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [rubanFiniteCoreRho, hexp (1 - ξ) hpos, zpow_neg, zpow_ofNat]
  ring

/-- **Curve- and tube-agnostic boundary-tangency theorem:**
At any boundary point `yStar` where `omega = (C * expNegInvGlue(1 - ξ)) • V` on an open
neighborhood `U` with `V(yStar) ≠ 0`, `C ≠ 0`, `Dξ(yStar)[w] = α * ⟪e, w⟫` (`α ≠ 0`),
and an interior approach curve `γ(s) → yStar` with `ξ(γ(s)) = s²` for `s → 1⁻`,
global Helmholtz vanishing forces `⟪e, v(yStar) - M.drift - M.spin yStar⟫ = 0`. -/
theorem general_boundaryTangency_of_expNegInvGlue (M : EulerRigidMotion)
    {v omega : E → E} (hv : ContDiff ℝ ∞ v)
    (hHelmAll : ∀ y, fderiv ℝ omega y (v y - M.drift - M.spin y) -
      fderiv ℝ v y (omega y) + M.spin (omega y) = 0)
    (yStar e : E) (U : Set E) (hU : IsOpen U) (hyStar : yStar ∈ U)
    (ξ : E → ℝ) (hξ : ContDiffOn ℝ ∞ ξ U)
    (V : E → E) (hV : ContDiffOn ℝ ∞ V U) (hVne : V yStar ≠ 0)
    (C α : ℝ) (hC : C ≠ 0) (hα : α ≠ 0)
    (hω_loc : ∀ y ∈ U, omega y = (C * rubanFiniteCoreRho (ξ y)) • V y)
    (hDξ_star : ∀ w, fderiv ℝ ξ yStar w = α * ⟪e, w⟫_ℝ)
    (γ : ℝ → E) (hγ_cont : ContinuousAt γ 1) (hγ_one : γ 1 = yStar)
    (hγ_ray : ∀ᶠ s in nhdsWithin (1 : ℝ) (Iio 1), γ s ∈ U ∧ ξ (γ s) = s ^ 2) :
    ⟪e, v yStar - M.drift - M.spin yStar⟫_ℝ = 0 := by
  let uRel : E → E := fun y => v y - M.drift - M.spin y
  let Rfun : E → E := fun y =>
    fderiv ℝ V y (uRel y) - fderiv ℝ v y (V y) + M.spin (V y)
  have huRel_cont : Continuous uRel := (hv.continuous.sub continuous_const).sub M.spin.continuous
  have hR_contAt : ContinuousAt Rfun yStar := by
    have hDV := ((hV.contDiffAt (hU.mem_nhds hyStar)).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
    have hDv : ContinuousAt (fderiv ℝ v) yStar :=
      (hv.continuous_fderiv (by simp)).continuousAt
    have hVc := (hV.contDiffAt (hU.mem_nhds hyStar)).continuousAt
    exact ((hDV.clm_apply huRel_cont.continuousAt).sub
      (hDv.clm_apply hVc)).add (M.spin.continuous.continuousAt.comp hVc)
  have hDξ_contAt : ContinuousAt (fun y => fderiv ℝ ξ y (uRel y)) yStar :=
    (((hξ.contDiffAt (hU.mem_nhds hyStar)).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt).clm_apply huRel_cont.continuousAt
  have hev_ray : ∀ᶠ s in nhdsWithin (1 : ℝ) (Iio 1),
      -(fderiv ℝ ξ (γ s) (uRel (γ s))) • V (γ s) + (1 - s ^ 2) ^ 2 • Rfun (γ s) = 0 := by
    have hpos_nhds : Ioi (0 : ℝ) ∈ nhds (1 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
    filter_upwards [hγ_ray, nhdsWithin_le_nhds hpos_nhds, self_mem_nhdsWithin] with s hs hs_pos hs_lt1
    rcases hs with ⟨hyU, hξs⟩
    have hs_pos' : 0 < s := hs_pos
    have hs_lt1' : s < 1 := hs_lt1
    set y := γ s
    have hξlt : ξ y < 1 := by rw [hξs]; nlinarith
    have hρ_pos : 0 < rubanFiniteCoreRho (ξ y) := rubanFiniteCoreRho_pos_of_lt_one hξlt
    have h1ms_pos : 0 < 1 - s ^ 2 := by nlinarith
    have hρ_deriv : HasDerivAt (fun r => C * rubanFiniteCoreRho r)
        (C * (-(1 - ξ y) ^ (-2 : ℤ) * rubanFiniteCoreRho (ξ y))) (ξ y) :=
      (deriv_rubanFiniteCoreRho_of_lt_one hξlt).const_mul C
    have hξ_at : HasFDerivAt ξ (fderiv ℝ ξ y) y :=
      ((hξ.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
    have hG_at : HasFDerivAt (fun x => C * rubanFiniteCoreRho (ξ x))
        ((C * (-(1 - ξ y) ^ (-2 : ℤ) * rubanFiniteCoreRho (ξ y))) • fderiv ℝ ξ y) y :=
      hρ_deriv.comp_hasFDerivAt y hξ_at
    have hV_at : HasFDerivAt V (fderiv ℝ V y) y :=
      ((hV.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
    have hω_at : HasFDerivAt omega
        ((C * rubanFiniteCoreRho (ξ y)) • fderiv ℝ V y +
          ((C * (-(1 - ξ y) ^ (-2 : ℤ) * rubanFiniteCoreRho (ξ y))) • fderiv ℝ ξ y).smulRight (V y))
        y := by
      refine (hG_at.smul hV_at).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hyU] with x hx
      exact hω_loc x hx
    have hHelm := hHelmAll y
    rw [hω_at.fderiv, hω_loc y hyU] at hHelm
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_smul, smul_eq_mul] at hHelm
    have hscale : ((1 - s ^ 2) ^ 2 / (C * rubanFiniteCoreRho (ξ y))) •
        ((C * rubanFiniteCoreRho (ξ y)) • fderiv ℝ V y (uRel y) +
          (C * (-(1 - ξ y) ^ (-2 : ℤ) * rubanFiniteCoreRho (ξ y)) * fderiv ℝ ξ y (uRel y)) • V y -
          (C * rubanFiniteCoreRho (ξ y)) • fderiv ℝ v y (V y) +
          (C * rubanFiniteCoreRho (ξ y)) • M.spin (V y)) = 0 := by
      rw [hHelm, smul_zero]
    have hGne : C * rubanFiniteCoreRho (ξ y) ≠ 0 := mul_ne_zero hC hρ_pos.ne'
    have hρ_s_ne : rubanFiniteCoreRho (s ^ 2) ≠ 0 := by rw [← hξs]; exact hρ_pos.ne'
    have hcoef1 : ((1 - s ^ 2) ^ 2 / (C * rubanFiniteCoreRho (ξ y))) *
        (C * rubanFiniteCoreRho (ξ y)) = (1 - s ^ 2) ^ 2 := by
      field_simp [hGne]
    have hcoef2 : ((1 - s ^ 2) ^ 2 / (C * rubanFiniteCoreRho (ξ y))) *
        (C * (-(1 - ξ y) ^ (-2 : ℤ) * rubanFiniteCoreRho (ξ y)) * fderiv ℝ ξ y (uRel y)) =
        -(fderiv ℝ ξ y (uRel y)) := by
      rw [hξs, zpow_neg, zpow_ofNat]
      field_simp [hC, h1ms_pos.ne', hρ_s_ne]
    simp only [smul_add, smul_sub, smul_smul, hcoef1, hcoef2] at hscale
    rw [show -(fderiv ℝ ξ y (uRel y)) • V y + (1 - s ^ 2) ^ 2 • Rfun y =
      (1 - s ^ 2) ^ 2 • fderiv ℝ V y (uRel y) + -(fderiv ℝ ξ y (uRel y)) • V y -
        (1 - s ^ 2) ^ 2 • fderiv ℝ v y (V y) + (1 - s ^ 2) ^ 2 • M.spin (V y) by
      dsimp only [Rfun]; simp only [smul_add, smul_sub]; abel]
    exact hscale
  have hγ_lim : Tendsto γ (nhdsWithin (1 : ℝ) (Iio 1)) (nhds yStar) := by
    rw [← hγ_one]; exact hγ_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hV_lim : Tendsto (fun s => V (γ s)) (nhdsWithin (1 : ℝ) (Iio 1)) (nhds (V yStar)) :=
    (hV.contDiffAt (hU.mem_nhds hyStar)).continuousAt.tendsto.comp hγ_lim
  have hDξ_lim : Tendsto (fun s => fderiv ℝ ξ (γ s) (uRel (γ s)))
      (nhdsWithin (1 : ℝ) (Iio 1)) (nhds (fderiv ℝ ξ yStar (uRel yStar))) :=
    hDξ_contAt.tendsto.comp hγ_lim
  have hR_lim : Tendsto (fun s => (1 - s ^ 2) ^ 2 • Rfun (γ s))
      (nhdsWithin (1 : ℝ) (Iio 1)) (nhds (0 : E)) := by
    have hpoly : Tendsto (fun s : ℝ => (1 - s ^ 2) ^ 2) (nhdsWithin (1 : ℝ) (Iio 1))
        (nhds ((1 - (1 : ℝ) ^ 2) ^ 2)) :=
      (by fun_prop : Continuous fun s : ℝ => (1 - s ^ 2) ^ 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    norm_num at hpoly
    simpa using hpoly.smul (hR_contAt.tendsto.comp hγ_lim)
  have htot := (hDξ_lim.neg.smul hV_lim).add hR_lim
  have hzero_lim : Tendsto (fun s => -(fderiv ℝ ξ (γ s) (uRel (γ s))) • V (γ s) +
      (1 - s ^ 2) ^ 2 • Rfun (γ s)) (nhdsWithin (1 : ℝ) (Iio 1)) (nhds (0 : E)) :=
    tendsto_const_nhds.congr' (hev_ray.mono fun _ hs => hs.symm)
  have hlim_eq : -(fderiv ℝ ξ yStar (uRel yStar)) • V yStar = 0 := by
    simpa using tendsto_nhds_unique htot hzero_lim
  have hDξ_zero : fderiv ℝ ξ yStar (uRel yStar) = 0 := by
    rcases smul_eq_zero.mp hlim_eq with h | h
    · linarith
    · exact absurd h hVne
  rw [hDξ_star] at hDξ_zero
  exact (mul_eq_zero.mp hDξ_zero).resolve_left hα

/-- **Combined generalized antipodal obstruction theorem:**
Any smooth divergence-free `v` with `curl v = omega` that admits a collinear pair
`yPlus - yMinus = c • e` of `expNegInvGlue` boundary points with strictly positive
`dimensionlessObstructionNorm` cannot admit a globally closed T064 pressure form for
any `EulerRigidMotion` in `SE(3)`. -/
theorem general_antipodal_obstruction
    {v omega : E → E} (hv : ContDiff ℝ ∞ v) (hω : ContDiff ℝ ∞ omega)
    (hcurl : ∀ x, spatialCurl v x = omega x)
    (hdiv : ∀ x, rubanFiniteCore_div_x v x = 0)
    (Γ L : ℝ) (e yPlus yMinus : E) (c : ℝ) (hcol : yPlus - yMinus = c • e)
    (hNormPos : 0 < dimensionlessObstructionNorm v Γ L e yPlus yMinus)
    (hTangPlus : ∀ M : EulerRigidMotion,
      (∀ y, fderiv ℝ omega y (v y - M.drift - M.spin y) -
        fderiv ℝ v y (omega y) + M.spin (omega y) = 0) →
      ⟪e, v yPlus - M.drift - M.spin yPlus⟫_ℝ = 0)
    (hTangMinus : ∀ M : EulerRigidMotion,
      (∀ y, fderiv ℝ omega y (v y - M.drift - M.spin y) -
        fderiv ℝ v y (omega y) + M.spin (omega y) = 0) →
      ⟪e, v yMinus - M.drift - M.spin yMinus⟫_ℝ = 0) :
    ∀ M : EulerRigidMotion,
      ¬ (∀ y w z, fderiv ℝ (M.pressureForm v) y w z = fderiv ℝ (M.pressureForm v) y z w) := by
  intro M hClosed
  have hHelm := general_helmholtz_eq_zero_of_closed M hv hω hcurl hdiv hClosed
  have h0 := antipodal_rigidMotion_cancellation M v e yPlus yMinus c hcol
    (hTangPlus M hHelm) (hTangMinus M hHelm)
  exact antipodalStrain_ne_zero_of_norm_pos hNormPos h0

/-! ### Layer 4: Explicit separation of Kernel-Verified vs Externally-Validated Evidence -/

/-- Explicit metadata record for an externally validated interval enclosure.
`kernelReplayed := False` makes explicit in the type that external interval arithmetic
is not replayed inside the Lean kernel. -/
structure ExternallyValidatedIntervalBound where
  witnessId : String
  scriptSha256 : String
  outputSha256 : String
  lo : ℝ
  hi : ℝ
  hValid : lo ≤ hi
  kernelReplayed : Prop := False

/-- Purely conditional bridge: if the true real value `val` is contained in `[b.lo, b.hi]`
and the interval excludes `0`, then `val ≠ 0`. -/
theorem externallyValidated_excludes_zero_implies_ne
    (b : ExternallyValidatedIntervalBound) {val : ℝ}
    (hMem : b.lo ≤ val ∧ val ≤ b.hi)
    (hExcl : 0 < b.lo ∨ b.hi < 0) :
    val ≠ 0 := by
  rcases hExcl with h | h <;> linarith

end

end SST.Verification.AntipodalObstruction
