import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SST.FiniteCore.RubanFiniteCoreExtension

/-!
# RC7-V6: static finite-core field lines

Use the increasing longitudinal coordinate on a graph through the nonzero
parameter field. The transverse pair rotates by the difference in the active
phase, preserving its radius. At zero circulation the flux field vanishes.
-/

namespace SST.FiniteCore

open Set

/-- Inside the support disk the profile is nonzero exactly when the circulation
amplitude is nonzero. -/
theorem rubanFiniteCoreG_uv_ne_zero_iff {Γ aStar u v : ℝ} (ha : 0 < aStar)
    (hinside : u ^ 2 + v ^ 2 < aStar ^ 2) :
    rubanFiniteCoreG_uv Γ aStar u v ≠ 0 ↔ Γ ≠ 0 := by
  have ha2 : 0 < aStar ^ 2 := pow_pos ha 2
  have hξ : rubanFiniteCoreXi aStar u v < 1 := by
    unfold rubanFiniteCoreXi
    exact (div_lt_iff₀ ha2).2 (by simpa using hinside)
  unfold rubanFiniteCoreG_uv rubanFiniteCoreG
  rw [mul_ne_zero_iff, div_ne_zero_iff]
  simp [(mul_pos Real.pi_pos ha2).ne', (rubanFiniteCoreFderiv_pos_of_lt_one hξ).ne']

/-- Arclength is not needed to parametrize the direction: dividing the actual
parameter field by its nonzero longitudinal component gives the transverse ODE
with the increasing longitudinal coordinate as independent variable. -/
theorem rubanFiniteCoreW_graph_hasDerivAt_iff {Γ aStar t : ℝ} {ψ u v : ℝ → ℝ}
    (hG : rubanFiniteCoreG_uv Γ aStar (u t) (v t) ≠ 0) :
    HasDerivAt (fun s => (s, u s, v s))
      ((rubanFiniteCoreG_uv Γ aStar (u t) (v t))⁻¹ •
        rubanFiniteCoreW Γ aStar ψ (t, u t, v t)) t ↔
      HasDerivAt u (-deriv ψ t * v t) t ∧ HasDerivAt v (deriv ψ t * u t) t := by
  set g := rubanFiniteCoreG_uv Γ aStar (u t) (v t)
  have hW : g⁻¹ • rubanFiniteCoreW Γ aStar ψ (t, u t, v t) =
      (1, -deriv ψ t * v t, deriv ψ t * u t) := by
    change (g⁻¹ * g, g⁻¹ * (g * (-deriv ψ t * v t)), g⁻¹ * (g * (deriv ψ t * u t))) = _
    simp [← mul_assoc, hG]
  rw [hW]
  constructor
  · intro h
    have hPair := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hPair,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hPair⟩
  · rintro ⟨hu, hv⟩
    exact (hasDerivAt_id' t).prodMk (hu.prodMk hv)

private theorem hasDerivAt_complexPair {u v : ℝ → ℝ} {du dv t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => (⟨u s, v s⟩ : ℂ)) (⟨du, dv⟩ : ℂ) t := by
  have hu' : HasDerivAt (fun s => (u s : ℂ)) (du : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hv' : HasDerivAt (fun s => (v s : ℂ)) (dv : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hv
  have he (x y : ℝ) : (x : ℂ) + (y : ℂ) * Complex.I = (⟨x, y⟩ : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hfun : (fun s => (u s : ℂ) + (v s : ℂ) * Complex.I) =
      fun s => (⟨u s, v s⟩ : ℂ) := funext fun s => he (u s) (v s)
  rw [← hfun, ← he du dv]
  exact hu'.add (hv'.mul_const Complex.I)

private theorem hasDerivAt_phaseExp {ψ : ℝ → ℝ} {ψ' t : ℝ} (h : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s => Complex.exp (Complex.I * (ψ s : ℂ)))
      (Complex.exp (Complex.I * (ψ t : ℂ)) * (Complex.I * (ψ' : ℂ))) t := by
  have hf : HasDerivAt (fun s => (ψ s : ℂ)) (ψ' : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  exact (hf.const_mul Complex.I).cexp

private theorem normSq_mul_phase (z : ℂ) (θ : ℝ) :
    Complex.normSq (z * Complex.exp (Complex.I * (θ : ℂ))) = Complex.normSq z := by
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.mul_re]

/-- Exact complex solution of the transverse equations on any open preconnected
longitudinal interval. The integrating factor uses the active winding phase. -/
theorem rubanFiniteCore_phase_eq {S : Set ℝ} (hS : IsOpen S) (hSc : IsPreconnected S)
    {ψ u v : ℝ → ℝ} (hψ : DifferentiableOn ℝ ψ S)
    (huv : ∀ s ∈ S, HasDerivAt u (-deriv ψ s * v s) s ∧ HasDerivAt v (deriv ψ s * u s) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S) :
    (⟨u t, v t⟩ : ℂ) =
      (⟨u t₀, v t₀⟩ : ℂ) * Complex.exp (Complex.I * ((ψ t - ψ t₀ : ℝ) : ℂ)) := by
  let z : ℝ → ℂ := fun s => ⟨u s, v s⟩
  let δ : ℝ → ℝ := fun s => ψ s - ψ t₀
  let F : ℝ → ℂ := fun s => z s * Complex.exp (Complex.I * (-δ s : ℝ))
  have hd (s) (hs : s ∈ S) : HasDerivAt F 0 s := by
    obtain ⟨hu, hv⟩ := huv s hs
    have hz : HasDerivAt z (Complex.I * ((deriv ψ s : ℝ) : ℂ) * z s) s := by
      convert hasDerivAt_complexPair hu hv using 1
      apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im, mul_comm]
    have hδ : HasDerivAt (fun r => -δ r) (-deriv ψ s) s :=
      ((((hψ s hs).differentiableAt (hS.mem_nhds hs)).hasDerivAt).sub_const (ψ t₀)).neg
    apply (hz.mul (hasDerivAt_phaseExp hδ)).congr_deriv
    push_cast
    ring
  have hF : F t = F t₀ :=
    hS.is_const_of_deriv_eq_zero hSc (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht ht₀
  have hF₀ : F t₀ = z t₀ := by simp [F, δ]
  change z t = z t₀ * Complex.exp (Complex.I * (δ t : ℂ))
  calc
    z t = F t * Complex.exp (Complex.I * (δ t : ℂ)) := by
      rw [show F t = z t * Complex.exp (Complex.I * (-δ t : ℝ)) from rfl, mul_assoc,
        ← Complex.exp_add, ← mul_add]
      simp
    _ = z t₀ * Complex.exp (Complex.I * (δ t : ℂ)) := by rw [hF, hF₀]

/-- Every graph tangent to the normalized nonzero field has the prescribed phase
evolution and constant Cartesian normal radius. -/
theorem rubanFiniteCoreW_graph_phase_radius {S : Set ℝ}
    (hS : IsOpen S) (hSc : IsPreconnected S) {Γ aStar : ℝ}
    {ψ u v : ℝ → ℝ} (hψ : DifferentiableOn ℝ ψ S)
    (hG : ∀ s ∈ S, rubanFiniteCoreG_uv Γ aStar (u s) (v s) ≠ 0)
    (hline : ∀ s ∈ S, HasDerivAt (fun t => (t, u t, v t))
      ((rubanFiniteCoreG_uv Γ aStar (u s) (v s))⁻¹ •
        rubanFiniteCoreW Γ aStar ψ (s, u s, v s)) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S) :
    (⟨u t, v t⟩ : ℂ) =
        (⟨u t₀, v t₀⟩ : ℂ) * Complex.exp (Complex.I * ((ψ t - ψ t₀ : ℝ) : ℂ)) ∧
      rubanFiniteCoreR2 (u t) (v t) = rubanFiniteCoreR2 (u t₀) (v t₀) := by
  have hphase := rubanFiniteCore_phase_eq hS hSc hψ
    (fun s hs => (rubanFiniteCoreW_graph_hasDerivAt_iff (hG s hs)).1 (hline s hs)) ht₀ ht
  refine ⟨hphase, ?_⟩
  have hr (x y : ℝ) : Complex.normSq (⟨x, y⟩ : ℂ) = rubanFiniteCoreR2 x y := by
    simp [Complex.normSq_apply, rubanFiniteCoreR2, pow_two]
  rw [← hr (u t) (v t), hphase, normSq_mul_phase, hr]

/-- The transverse complex path issued from `z₀` at longitudinal label `t₀`. -/
noncomputable def rubanFiniteCorePhasePath (ψ : ℝ → ℝ) (t₀ : ℝ) (z₀ : ℂ)
    (t : ℝ) : ℂ :=
  z₀ * Complex.exp (Complex.I * ((ψ t - ψ t₀ : ℝ) : ℂ))

theorem rubanFiniteCorePhasePath_initial (ψ : ℝ → ℝ) (t₀ : ℝ) (z₀ : ℂ) :
    rubanFiniteCorePhasePath ψ t₀ z₀ t₀ = z₀ := by
  simp [rubanFiniteCorePhasePath]

set_option maxHeartbeats 600000 in
/-- Starting in the open support disk with nonzero circulation gives a graph
that is tangent to the normalized field wherever the active phase is differentiable. -/
theorem rubanFiniteCorePhasePath_graph_hasDerivAt {Γ aStar t₀ t : ℝ} {z₀ : ℂ}
    {ψ : ℝ → ℝ} (hψ : DifferentiableAt ℝ ψ t) (ha : 0 < aStar) (hΓ : Γ ≠ 0)
    (hinside : Complex.normSq z₀ < aStar ^ 2) :
    let z := rubanFiniteCorePhasePath ψ t₀ z₀
    HasDerivAt (fun s => (s, (z s).re, (z s).im))
      ((rubanFiniteCoreG_uv Γ aStar (z t).re (z t).im)⁻¹ •
        rubanFiniteCoreW Γ aStar ψ (t, (z t).re, (z t).im)) t := by
  let z := rubanFiniteCorePhasePath ψ t₀ z₀
  have hr : (z t).re ^ 2 + (z t).im ^ 2 < aStar ^ 2 := by
    have hn : Complex.normSq (z t) = Complex.normSq z₀ := normSq_mul_phase _ _
    simpa [Complex.normSq_apply, pow_two] using hn.trans_lt hinside
  have hh : HasDerivAt z (Complex.I * ((deriv ψ t : ℝ) : ℂ) * z t) t := by
    apply ((hasDerivAt_phaseExp (hψ.hasDerivAt.sub_const (ψ t₀))).const_mul z₀).congr_deriv
    dsimp [z, rubanFiniteCorePhasePath]
    ring
  have hG := (rubanFiniteCoreG_uv_ne_zero_iff ha hr).2 hΓ
  apply (rubanFiniteCoreW_graph_hasDerivAt_iff (ψ := ψ)
    (u := fun s => (z s).re) (v := fun s => (z s).im) hG).2
  constructor
  · simpa [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, mul_comm] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh
  · simpa [Function.comp_def, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, mul_comm] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hh

set_option maxHeartbeats 600000 in
/-- The spatial image is tangent to the existing Piola vorticity field. Its
longitudinal parametrization rescales that field by the Jacobian divided by
the signed longitudinal flux density. -/
theorem rubanFiniteCorePhasePath_spatial_hasDerivAt (g : RubanFiniteCoreGeometry)
    {Γ t₀ t : ℝ} {z₀ : ℂ} {ψ : ℝ → ℝ} (hψ : DifferentiableAt ℝ ψ t)
    (hper : Function.Periodic (deriv ψ) (2 * Real.pi)) (hΓ : Γ ≠ 0)
    (hinside : Complex.normSq z₀ < g.aStar ^ 2) :
    let z := rubanFiniteCorePhasePath ψ t₀ z₀
    let p : ℝ × ℝ × ℝ := (t, (z t).re, (z t).im)
    HasDerivAt (fun s => rubanTubularLift g.R0 g.b (s, (z s).re, (z s).im))
      ((rubanFiniteCoreJ g.R0 g.b p / rubanFiniteCoreG_uv Γ g.aStar p.2.1 p.2.2) •
        rubanFiniteCoreOmegaGlobal g Γ ψ (rubanTubularLift g.R0 g.b p)) t := by
  let z := rubanFiniteCorePhasePath ψ t₀ z₀
  let p : ℝ × ℝ × ℝ := (t, (z t).re, (z t).im)
  have hr : Complex.normSq (z t) < g.aStar ^ 2 :=
    (normSq_mul_phase _ _).trans_lt hinside
  have hp : p.2 ∈ openDisk g.a :=
    g.supportDisk_subset_tubeDisk (show p.2 ∈ g.supportDisk from by
      simpa [p, RubanFiniteCoreGeometry.supportDisk, openDisk, Complex.normSq_apply, pow_two] using hr)
  have hJ := rubanFiniteCoreJ_ne_zero_of_mem_disk g.hR0 g.hb_lo g.hb_hi g.hadm hp
  have hΦ : HasFDerivAt (rubanTubularLift g.R0 g.b) (rubanFiniteCoreA g.R0 g.b p) p :=
    rubanTubularMap_hasFDerivAt g.hR0 g.hb0 g.hb1 _ _ _
  have hgraph := rubanFiniteCorePhasePath_graph_hasDerivAt (t₀ := t₀) hψ g.haStar_pos hΓ hinside
  apply (hΦ.comp_hasDerivAt t hgraph).congr_deriv
  have hΩ : rubanFiniteCoreOmegaGlobal g Γ ψ (rubanTubularLift g.R0 g.b p) =
      rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar ψ) p :=
    rubanFiniteCoreOmegaGlobal_eq_omegaParam_at_lift g hper _ _ _ hp
  change rubanFiniteCoreA g.R0 g.b p
      ((rubanFiniteCoreG_uv Γ g.aStar p.2.1 p.2.2)⁻¹ • rubanFiniteCoreW Γ g.aStar ψ p) =
    (rubanFiniteCoreJ g.R0 g.b p / rubanFiniteCoreG_uv Γ g.aStar p.2.1 p.2.2) •
      rubanFiniteCoreOmegaGlobal g Γ ψ (rubanTubularLift g.R0 g.b p)
  rw [hΩ, rubanFiniteCoreOmegaParam, map_smul, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hJ, one_mul]

/-- An orientation cannot be extracted from the zero-circulation parameter field. -/
theorem rubanFiniteCoreW_zero_circulation (aStar : ℝ) (ψ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    rubanFiniteCoreW 0 aStar ψ p = 0 := by
  simp [rubanFiniteCoreW, rubanFiniteCoreG_uv, rubanFiniteCoreG]

/-- The global spatial vorticity vanishes at zero circulation. -/
theorem rubanFiniteCoreOmegaGlobal_zero_circulation (g : RubanFiniteCoreGeometry)
    (ψ : ℝ → ℝ) (x : EulerSpace3) :
    rubanFiniteCoreOmegaGlobal g 0 ψ x = 0 := by
  unfold rubanFiniteCoreOmegaGlobal
  split
  · simp [rubanFiniteCoreOmegaParam, rubanFiniteCoreW_zero_circulation]
  · rfl

/-- Every integral curve of the zero-circulation field is constant on an open
preconnected parameter interval. -/
theorem rubanFiniteCoreW_zero_circulation_curve_constant {S : Set ℝ}
    (hS : IsOpen S) (hSc : IsPreconnected S) {aStar : ℝ} {ψ : ℝ → ℝ}
    {c : ℝ → ℝ × ℝ × ℝ} (hc : ∀ t ∈ S, HasDerivAt c (rubanFiniteCoreW 0 aStar ψ (c t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S) : c t = c t₀ := by
  refine hS.is_const_of_deriv_eq_zero hSc
    (fun s hs => (hc s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_) ht ht₀
  rw [(hc s hs).deriv, rubanFiniteCoreW_zero_circulation]
  rfl

end SST.FiniteCore
