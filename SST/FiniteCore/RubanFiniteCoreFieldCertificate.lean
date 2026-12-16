import SST.FiniteCore.RubanFiniteCoreCirculation
import SST.FiniteCore.RubanTwistedRibbon
import SST.Vorticity.Helicity

/-!
# RC8-P0: packaged global finite-core field certificate

Bundles existing RC7 V0–V5 endpoints for `rubanFiniteCoreOmegaGlobal` with concrete
phase periodicity lemmas and thin Cartesian adapters. No duplicated divergence or
curl calculus; no new theorem family.
-/

namespace SST.FiniteCore

open Real Helicity
open scoped ContDiff InnerProductSpace Topology

/-! ### Concrete phase derivative periodicity -/

/-- Native unwound phase `χ ≡ 0` has identically zero (hence `2π`-periodic) derivative. -/
theorem rubanNativePhase_deriv_periodic :
    Function.Periodic (deriv (fun _ : ℝ => (0 : ℝ))) (2 * Real.pi) := by
  intro t
  simp [deriv_const]

theorem rubanAngularWindingPhase_deriv_eq (m : ℤ) (t : ℝ) :
    deriv (rubanAngularWindingPhase m) t = (m : ℝ) := by
  have hfun : rubanAngularWindingPhase m = fun u : ℝ => (m : ℝ) * u :=
    funext (rubanAngularWindingPhase_eq_mul m)
  have h : HasDerivAt (fun u : ℝ => (m : ℝ) * u) ((m : ℝ) * 1) t :=
    (hasDerivAt_id' t).const_mul (m : ℝ)
  simp [hfun, mul_one, h.deriv]

/-- Angular winding phase `χ(t) = m t` has constant derivative `m`, hence `2π`-periodic. -/
theorem rubanAngularWindingPhase_deriv_periodic (m : ℤ) :
    Function.Periodic (deriv (rubanAngularWindingPhase m)) (2 * Real.pi) := by
  intro t
  simp [rubanAngularWindingPhase_deriv_eq]

theorem rubanArclengthPhase_hasDerivAt {b : ℝ} (_hb0 : 0 ≤ b) (_hb1 : b < 1) (t : ℝ) :
    HasDerivAt (rubanArclengthPhase b)
      (rubanSpeedFactor b t / rubanSpeedFactorPeriod b) t := by
  have hfun : rubanArclengthPhase b =
      fun u => (∫ θ in (0 : ℝ)..u, rubanSpeedFactor b θ) * (rubanSpeedFactorPeriod b)⁻¹ := by
    funext u
    simp [rubanArclengthPhase, div_eq_mul_inv]
  have hnum := ruban_integral_speedFactor_hasDerivAt (b := b) t
  have h :
      HasDerivAt (fun u => (∫ θ in (0 : ℝ)..u, rubanSpeedFactor b θ) *
          (rubanSpeedFactorPeriod b)⁻¹)
        (rubanSpeedFactor b t * (rubanSpeedFactorPeriod b)⁻¹) t :=
    hnum.mul_const _
  simpa [hfun, div_eq_mul_inv] using h

theorem rubanArclengthPhase_deriv_eq {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    deriv (rubanArclengthPhase b) t =
      rubanSpeedFactor b t / rubanSpeedFactorPeriod b :=
  (rubanArclengthPhase_hasDerivAt hb0 hb1 t).deriv

theorem rubanArclengthWindingPhase_hasDerivAt {b : ℝ} (m : ℤ)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    HasDerivAt (rubanArclengthWindingPhase b m)
      ((2 * Real.pi) * (m : ℝ) * (rubanSpeedFactor b t / rubanSpeedFactorPeriod b)) t := by
  have hphase := rubanArclengthPhase_hasDerivAt hb0 hb1 t
  have hfun : rubanArclengthWindingPhase b m =
      fun u => (2 * Real.pi) * (m : ℝ) * rubanArclengthPhase b u := rfl
  have h :
      HasDerivAt (fun u => (2 * Real.pi) * (m : ℝ) * rubanArclengthPhase b u)
        ((2 * Real.pi) * (m : ℝ) * (rubanSpeedFactor b t / rubanSpeedFactorPeriod b)) t := by
    simpa [mul_assoc] using hphase.const_mul ((2 * Real.pi) * (m : ℝ))
  rwa [← hfun] at h

theorem rubanArclengthWindingPhase_deriv_eq {b : ℝ} (m : ℤ)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    deriv (rubanArclengthWindingPhase b m) t =
      (2 * Real.pi) * (m : ℝ) * (rubanSpeedFactor b t / rubanSpeedFactorPeriod b) :=
  (rubanArclengthWindingPhase_hasDerivAt m hb0 hb1 t).deriv

/-- Equal-arclength winding phase has `2π`-periodic derivative via speed-factor periodicity. -/
theorem rubanArclengthWindingPhase_deriv_periodic {b : ℝ} (m : ℤ)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Function.Periodic (deriv (rubanArclengthWindingPhase b m)) (2 * Real.pi) := by
  intro t
  rw [rubanArclengthWindingPhase_deriv_eq m hb0 hb1 (t + 2 * Real.pi),
    rubanArclengthWindingPhase_deriv_eq m hb0 hb1 t, rubanSpeedFactor_periodic b t]

/-! ### Helicity.div ↔ rubanFiniteCore_div_x (Cartesian, time-independent) -/

/-- Time-independent spacetime lift of a spatial Euler field. -/
noncomputable def rubanFiniteCoreTimeIndependentLift
    (omega : EulerSpace3 → EulerSpace3) : Helicity.SpaceTime → EulerSpace3 :=
  fun q => omega q.2

theorem rubanFiniteCoreTimeIndependentLift_differentiableAt
    {omega : EulerSpace3 → EulerSpace3} {x : EulerSpace3} {t : ℝ}
    (homega : DifferentiableAt ℝ omega x) :
    DifferentiableAt ℝ (rubanFiniteCoreTimeIndependentLift omega) (t, x) :=
  homega.comp (t, x) differentiableAt_snd

/-- For a time-independent ContDiff/Differentiable spatial field, Helicity's Cartesian
divergence of the spacetime lift equals the finite-core spatial `div_x` at the same point. -/
theorem helicity_div_eq_rubanFiniteCore_div_x
    {omega : EulerSpace3 → EulerSpace3} {x : EulerSpace3} {t : ℝ}
    (homega : DifferentiableAt ℝ omega x) :
    Helicity.div (Helicity.components (rubanFiniteCoreTimeIndependentLift omega)) (t, x) =
      rubanFiniteCore_div_x omega x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let u := rubanFiniteCoreTimeIndependentLift omega
  have hu : DifferentiableAt ℝ u (t, x) :=
    rubanFiniteCoreTimeIndependentLift_differentiableAt homega
  have hSpace (i : Fin 3) :
      (fderiv ℝ (fun y : EulerSpace3 => u (t, y)) x (e i)) i =
        Helicity.spacePartial i (Helicity.components u i) (t, x) := by
    let L : EulerSpace3 →L[ℝ] Helicity.SpaceTime :=
      (0 : EulerSpace3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ EulerSpace3)
    have hLine : HasFDerivAt (fun y : EulerSpace3 => (t, y)) L x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hAt : HasFDerivAt u (fderiv ℝ u (t, x)) (t, x) := hu.hasFDerivAt
    have hSlice : fderiv ℝ (fun y => u (t, y)) x = fderiv ℝ u (t, x) ∘L L :=
      (hAt.comp x hLine).fderiv
    have hComp : fderiv ℝ (Helicity.components u i) (t, x) =
        EuclideanSpace.proj i ∘L fderiv ℝ u (t, x) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (t, x) hu.hasFDerivAt).fderiv
    change (fderiv ℝ (fun y => u (t, y)) x (e i)) i =
      fderiv ℝ (Helicity.components u i) (t, x) (Helicity.spaceDirection i)
    rw [hSlice, hComp]
    rfl
  have hslice : (fun y : EulerSpace3 => u (t, y)) = omega := by
    funext y
    rfl
  rw [rubanFiniteCore_div_x, ← hslice]
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change Helicity.div (Helicity.components u) (t, x) =
    (fderiv ℝ (fun y => u (t, y)) x (e 0)) 0 +
      (fderiv ℝ (fun y => u (t, y)) x (e 1)) 1 +
      (fderiv ℝ (fun y => u (t, y)) x (e 2)) 2
  rw [hSpace, hSpace, hSpace]
  rfl

theorem helicity_div_eq_rubanFiniteCore_div_x_of_contDiff
    {omega : EulerSpace3 → EulerSpace3} (homega : ContDiff ℝ ∞ omega)
    (x : EulerSpace3) (t : ℝ) :
    Helicity.div (Helicity.components (rubanFiniteCoreTimeIndependentLift omega)) (t, x) =
      rubanFiniteCore_div_x omega x :=
  helicity_div_eq_rubanFiniteCore_div_x (homega.differentiable (by simp)).differentiableAt

/-! ### Determinant / polar naming adapters -/

/-- Volume Jacobian of the tubular chart equals the Fréchet determinant (named P0 adapter). -/
theorem rubanFiniteCoreVolumeJacobian_eq_fderiv_det {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) (p : ℝ × ℝ × ℝ) :
    rubanFiniteCoreJ R0 b p =
      rubanTubularMap_fderiv_det R0 b p.1 p.2.1 p.2.2 :=
  rubanFiniteCoreJ_eq_fderiv_det hR0 hb0 hb1 p

/-- Polar disk integrand already includes the planar Jacobian factor `r`. -/
theorem rubanFiniteCoreCrossSectionIntegrand_polarJacobian
    (g : RubanFiniteCoreGeometry) (Γ : ℝ) (χ : ℝ → ℝ) (t r θ : ℝ) :
    rubanFiniteCoreCrossSectionIntegrand g Γ χ t r θ =
      ⟪rubanFiniteCoreOmegaGlobal g Γ χ
          (rubanTubularMap g.R0 g.b t (r * Real.cos θ) (r * Real.sin θ)),
        rubanUnitTangent g.R0 g.b t⟫_ℝ * r :=
  rfl

/-! ### Packaged certificate -/

/-- Bundled RC7 global finite-core field data: geometry, amplitude, and admissible phase. -/
structure RubanFiniteCoreFieldCertificate where
  g : RubanFiniteCoreGeometry
  Γ : ℝ
  χ : ℝ → ℝ
  hχ : ContDiff ℝ ∞ χ
  hχ'per : Function.Periodic (deriv χ) (2 * Real.pi)

namespace RubanFiniteCoreFieldCertificate

variable (c : RubanFiniteCoreFieldCertificate)

/-- Auto-discharge of `hChiDiv` from the Story-3 parameter divergence identity. -/
theorem hChiDiv :
    rubanParam_div (rubanFiniteCoreW c.Γ c.g.aStar c.χ) = fun _ => (0 : ℝ) := by
  funext q
  obtain ⟨t, u, v⟩ := q
  rw [← rubanFiniteCore_div_p_eq_param_div]
  exact rubanFiniteCore_div_p_eq_zero c.g.haStar_pos.ne' c.hχ t u v

/-- Global vorticity packaged by the certificate. -/
noncomputable def omega : EulerSpace3 → EulerSpace3 :=
  rubanFiniteCoreOmegaGlobal c.g c.Γ c.χ

theorem omega_contDiff : ContDiff ℝ ∞ c.omega :=
  rubanFiniteCoreOmegaGlobal_contDiff c.g c.hχ c.hχ'per

theorem omega_hasCompactSupport : HasCompactSupport c.omega :=
  rubanFiniteCoreOmegaGlobal_hasCompactSupport c.g c.Γ c.χ

theorem omega_div_x_eq_zero (x : EulerSpace3) :
    rubanFiniteCore_div_x c.omega x = 0 :=
  rubanFiniteCoreOmegaGlobal_div_x_eq_zero c.g c.hχ c.hχ'per c.hChiDiv x

theorem circulation_eq_Gamma (t : ℝ) :
    rubanFiniteCoreCirculationIntegral c.g c.Γ c.χ t = c.Γ :=
  rubanFiniteCoreCirculationIntegral_eq_Gamma c.g c.hχ'per t

theorem omega_helicity_div_eq_zero (t : ℝ) (x : EulerSpace3) :
    Helicity.div (Helicity.components (rubanFiniteCoreTimeIndependentLift c.omega)) (t, x) =
      0 := by
  rw [helicity_div_eq_rubanFiniteCore_div_x_of_contDiff c.omega_contDiff]
  exact c.omega_div_x_eq_zero x

end RubanFiniteCoreFieldCertificate

/-- Native phase certificate (`χ ≡ 0`). -/
noncomputable def rubanFiniteCoreFieldCertificate_native
    (g : RubanFiniteCoreGeometry) (Γ : ℝ) : RubanFiniteCoreFieldCertificate where
  g := g
  Γ := Γ
  χ := fun _ => (0 : ℝ)
  hχ := contDiff_const
  hχ'per := rubanNativePhase_deriv_periodic

/-- Angular winding phase certificate. -/
noncomputable def rubanFiniteCoreFieldCertificate_angular
    (g : RubanFiniteCoreGeometry) (Γ : ℝ) (m : ℤ) : RubanFiniteCoreFieldCertificate where
  g := g
  Γ := Γ
  χ := rubanAngularWindingPhase m
  hχ := rubanAngularWindingPhase_contDiff m
  hχ'per := rubanAngularWindingPhase_deriv_periodic m

/-- Equal-arclength winding phase certificate (uses geometry `b` bounds). -/
noncomputable def rubanFiniteCoreFieldCertificate_arclength
    (g : RubanFiniteCoreGeometry) (Γ : ℝ) (m : ℤ) : RubanFiniteCoreFieldCertificate where
  g := g
  Γ := Γ
  χ := rubanArclengthWindingPhase g.b m
  hχ := rubanArclengthWindingPhase_contDiff m g.hb0 g.hb1
  hχ'per := rubanArclengthWindingPhase_deriv_periodic m g.hb0 g.hb1

/-! ### IBP / distributional pairing status (optional stretch deferred) -/

/-- P0 keeps the classical/distributional agreement as a status note. A dedicated weak IBP
identity against arbitrary compactly supported test functions is not packaged here; reuse
`Helicity.integral_div_eq_boxBoundaryFlux` / product-rule lemmas when Story A needs it. -/
def rubanFiniteCoreFieldCertificateIBPNote : String :=
  "P0_IBP_STATUS: classical div_x=0 and ContDiff/HasCompactSupport are packaged; \
weak IBP pairing against compactly supported test functions is NOT proved in P0 \
(reuse Helicity box divergence theorem / product rule when Story A requires it)."

theorem rubanFiniteCoreFieldCertificateIBPNote_recorded :
    rubanFiniteCoreFieldCertificateIBPNote =
      "P0_IBP_STATUS: classical div_x=0 and ContDiff/HasCompactSupport are packaged; \
weak IBP pairing against compactly supported test functions is NOT proved in P0 \
(reuse Helicity box divergence theorem / product rule when Story A requires it)." :=
  rfl

end SST.FiniteCore
