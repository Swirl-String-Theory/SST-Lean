import SST.Relativity.Minkowski
import Research.Penrose.DirectionGram
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-! # Massive (+---) kinematics and the source signature adapter -/

open scoped BigOperators Matrix Topology
open Filter SST.Relativity

namespace SST.Penrose.MassiveKinematics

noncomputable section

def sourceInner (p q : MinkowskiSpace) : ℝ := -minkowskiInner p q

theorem source_signature_adapter (p q : MinkowskiSpace) :
    sourceInner p q = p 0*q 0-p 1*q 1-p 2*q 2-p 3*q 3 := by
  unfold sourceInner minkowskiInner
  ring

theorem sourceInner_comm (p q : MinkowskiSpace) : sourceInner p q = sourceInner q p := by
  simp [sourceInner,minkowskiInner_symm]

theorem sourceInner_add_left (p q r : MinkowskiSpace) :
    sourceInner (p+q) r = sourceInner p r+sourceInner q r := by
  simp [sourceInner,minkowskiInner_add_left,add_comm]

theorem sourceInner_smul_left (a : ℝ) (p q : MinkowskiSpace) :
    sourceInner (a • p) q = a*sourceInner p q := by
  simp [sourceInner,minkowskiInner_smul_left]

theorem pair_mass_gram (p q : MinkowskiSpace) :
    sourceInner p q = (sourceInner (p+q) (p+q)-sourceInner p p-sourceInner q q)/2 := by
  simp [source_signature_adapter]
  ring

def kallen (a b c : ℝ) : ℝ := a^2+b^2+c^2-2*a*b-2*a*c-2*b*c

theorem kallen_mass_factor (m a b : ℝ) :
    kallen (m^2) (a^2) (b^2) = (m^2-(a+b)^2)*(m^2-(a-b)^2) := by
  unfold kallen
  ring

theorem massive_threshold_kallen {m a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ m) :
    0 ≤ kallen (m^2) (a^2) (b^2) := by
  rw [kallen_mass_factor]
  apply mul_nonneg
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ m+(a+b))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ m+(a+b)), mul_pos ha hb]

theorem massive_threshold_zero (a b : ℝ) : kallen ((a+b)^2) (a^2) (b^2)=0 := by
  rw [kallen_mass_factor, sub_self, zero_mul]

theorem com_momentum_squared_from_shells (m a b e₁ e₂ qSq : ℝ) (hm : m ≠ 0)
    (hsum : e₁+e₂=m) (h₁ : e₁^2-qSq=a^2) (h₂ : e₂^2-qSq=b^2) :
    qSq = kallen (m^2) (a^2) (b^2)/(4*m^2) := by
  have henergy : 2*m*e₁ = m^2+a^2-b^2 := by
    rw [← hsum]
    linear_combination h₁-h₂
  unfold kallen
  field_simp
  linear_combination (2*m*e₁+(m^2+a^2-b^2))*henergy-4*m^2*h₁

def restProjection (p q : MinkowskiSpace) : MinkowskiSpace :=
  q-(sourceInner p q/sourceInner p p) • p

theorem restProjection_orthogonal (p q : MinkowskiSpace) (hp : sourceInner p p ≠ 0) :
    sourceInner (restProjection p q) p = 0 := by
  have hsub (x y : MinkowskiSpace) :
      sourceInner (x-y) p = sourceInner x p-sourceInner y p := by
    rw [sub_eq_add_neg,sourceInner_add_left,← neg_one_smul ℝ y,sourceInner_smul_left]
    ring
  rw [restProjection,hsub,sourceInner_smul_left,sourceInner_comm q p,div_mul_cancel₀ _ hp,sub_self]

theorem rest_frame_spatial_gram {ι : Type*} [Fintype ι] (V : Matrix (Fin 3) ι ℝ) :
    (Vᵀ*V).PosSemidef ∧ (Vᵀ*V).rank ≤ 3 := by
  constructor
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self V
  · rw [Matrix.rank_transpose_mul_self]
    simpa only [Fintype.card_fin] using V.rank_le_card_height

def pauliLubanski (p : MinkowskiSpace) (spin boost : Fin 3 → ℝ) : MinkowskiSpace :=
  ![p 1*spin 0+p 2*spin 1+p 3*spin 2,
    p 0*spin 0-p 2*boost 2+p 3*boost 1,
    p 0*spin 1-p 3*boost 0+p 1*boost 2,
    p 0*spin 2-p 1*boost 1+p 2*boost 0]

theorem pauliLubanski_orthogonal (p : MinkowskiSpace) (spin boost : Fin 3 → ℝ) :
    sourceInner (pauliLubanski p spin boost) p = 0 := by
  rw [source_signature_adapter]
  change (p 1*spin 0+p 2*spin 1+p 3*spin 2)*p 0 -
    (p 0*spin 0-p 2*boost 2+p 3*boost 1)*p 1 -
    (p 0*spin 1-p 3*boost 0+p 1*boost 2)*p 2 -
    (p 0*spin 2-p 1*boost 1+p 2*boost 0)*p 3 = 0
  ring

def atRest (energy : ℝ) : MinkowskiSpace := ![energy,0,0,0]

theorem pauliLubanski_rest_casimir (energy : ℝ) (spin boost : Fin 3 → ℝ) :
    sourceInner (pauliLubanski (atRest energy) spin boost) (pauliLubanski (atRest energy) spin boost) =
      -energy^2*(spin 0^2+spin 1^2+spin 2^2) := by
  rw [source_signature_adapter]
  simp [pauliLubanski,atRest]
  ring

def wedgeSquared (p q : MinkowskiSpace) : ℝ :=
  sourceInner p q ^ 2-sourceInner p p * sourceInner q q

theorem wedgeSquared_dilation (a : ℝ) (p q : MinkowskiSpace) :
    wedgeSquared (a • p) (a • q) = a^4*wedgeSquared p q := by
  simp [wedgeSquared,source_signature_adapter]
  ring

theorem sourceInner_dilation (a : ℝ) (p q : MinkowskiSpace) :
    sourceInner (a • p) (a • q) = a^2*sourceInner p q := by
  simp [source_signature_adapter]
  ring

theorem pauliLubanski_dilation (a : ℝ) (p : MinkowskiSpace) (spin boost : Fin 3 → ℝ) :
    pauliLubanski (a • p) spin boost = a • pauliLubanski p spin boost := by
  funext i
  fin_cases i <;> simp [pauliLubanski] <;> ring

def wedgeMagnitude (p q : MinkowskiSpace) : ℝ := Real.sqrt (wedgeSquared p q)

theorem wedgeMagnitude_dilation (a : ℝ) (p q : MinkowskiSpace) :
    wedgeMagnitude (a • p) (a • q) = a^2*wedgeMagnitude p q := by
  unfold wedgeMagnitude
  rw [wedgeSquared_dilation, Real.sqrt_mul (by positivity),
    show a^4=(a^2)^2 by ring, Real.sqrt_sq (sq_nonneg a)]

def relativeHelicity (p q w : MinkowskiSpace) (ℏ : ℝ) : ℝ :=
  sourceInner w q/(ℏ*wedgeMagnitude p q)

def projectedAngleCosine (p q r : MinkowskiSpace) : ℝ :=
  (sourceInner p q*sourceInner p r-sourceInner p p*sourceInner q r)/
    (wedgeMagnitude p q*wedgeMagnitude p r)

theorem relativeHelicity_dilation {a ℏ : ℝ} (p q w : MinkowskiSpace) (ha : 0 < a)
    (hh : 0 < ℏ) (hd : 0 < wedgeMagnitude p q) :
    relativeHelicity (a • p) (a • q) (a • w) ℏ = relativeHelicity p q w ℏ := by
  unfold relativeHelicity
  rw [sourceInner_dilation,wedgeMagnitude_dilation]
  field_simp [ha.ne',hh.ne',hd.ne']

theorem projectedAngleCosine_dilation {a : ℝ} (p q r : MinkowskiSpace) (ha : 0 < a)
    (hq : 0 < wedgeMagnitude p q) (hr : 0 < wedgeMagnitude p r) :
    projectedAngleCosine (a • p) (a • q) (a • r) = projectedAngleCosine p q r := by
  unfold projectedAngleCosine
  simp only [sourceInner_dilation,wedgeMagnitude_dilation]
  field_simp [ha.ne',hq.ne',hr.ne']

def projectionResidual (s l₁ l₂ t : ℝ) : ℝ :=
  s^2-(l₁^2+l₂^2-2*l₁*l₂*t)/(1-t^2)

theorem projectionResidual_from_orthogonal_coordinates (s l z t r h : ℝ)
    (htr : t^2+r^2=1) (hr : r ≠ 0) (hnorm : s^2=l^2+z^2+h^2) :
    projectionResidual s l (t*l+r*z) t = h^2 := by
  have hr' : 1-t^2 ≠ 0 := by
    rw [show 1-t^2=r^2 by linarith]
    exact pow_ne_zero _ hr
  unfold projectionResidual
  field_simp
  linear_combination -(z^2)*htr + (1-t^2)*hnorm

theorem two_projection_forbidden_example : projectionResidual 2 2 2 0 = -4 := by
  norm_num [projectionResidual]

theorem vertex_row_projection_closure (p q r w : MinkowskiSpace)
    (h : p+q+r=0) (hw : sourceInner w p=0) :
    sourceInner w q+sourceInner w r=0 := by
  have hzero : sourceInner (p+q+r) w=0 := by rw [h]; simp [sourceInner,minkowskiInner]
  rw [sourceInner_add_left,sourceInner_add_left,sourceInner_comm p w,hw,zero_add] at hzero
  rw [sourceInner_comm w q,sourceInner_comm w r,hzero]

def wignerSectionElement {G X : Type*} [Group G] [MulAction G X]
    (sectionMap : X → G) (g : G) (p : X) : G :=
  (sectionMap (g • p))⁻¹*g*sectionMap p

theorem wigner_rotation_cocycle {G X : Type*} [Group G] [MulAction G X]
    (sectionMap : X → G) (g h : G) (p : X) :
    wignerSectionElement sectionMap (g*h) p =
      wignerSectionElement sectionMap g (h • p)*wignerSectionElement sectionMap h p := by
  unfold wignerSectionElement
  rw [mul_smul]
  group

theorem wigner_rotation_fixes_rest {G X : Type*} [Group G] [MulAction G X]
    (sectionMap : X → G) (rest p : X) (g : G) (h : ∀ q, sectionMap q • rest=q) :
    wignerSectionElement sectionMap g p • rest=rest := by
  unfold wignerSectionElement
  simp only [mul_smul,h]
  calc
    _ = (sectionMap (g • p))⁻¹ • (sectionMap (g • p) • rest) := by rw [h]
    _ = rest := inv_smul_smul _ _

theorem mass_phase_radial_derivative_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (phase : V → ℝ) (masses : V) (rate : ℝ)
    (hscale : ∀ a : ℝ, 0 < a → phase (a • masses)=phase masses)
    (hderiv : HasDerivAt (fun a : ℝ => phase (a • masses)) rate 1) :
    rate=0 := by
  have hnear : (fun a : ℝ => phase (a • masses)) =ᶠ[𝓝 (1 : ℝ)] fun _ => phase masses :=
    (eventually_gt_nhds (show (0 : ℝ)<1 by norm_num)).mono fun a ha => hscale a ha
  exact hderiv.unique ((hasDerivAt_const (1 : ℝ) (phase masses)).congr_of_eventuallyEq hnear)

end
end SST.Penrose.MassiveKinematics
