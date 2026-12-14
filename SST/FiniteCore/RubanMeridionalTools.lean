import SST.Vorticity.LinkingInvariance
import SST.Vorticity.HopfIntegral
import SST.Vorticity.Ribbon

/-!
# Gauss-linking tools for the Ruban meridional campaign (S1.5)

Generic, curve-agnostic lemmas used by `RubanMeridionalLinking`:

* `vec3` coordinate vectors and `mkCore`, a closed `Core` from a `C¹` curve on `[a,b]`;
* the double-integral formula `gaussLinking_mkCore` (no assumed value);
* additivity of the Gauss integral over adjacent parameter intervals;
* a one-parameter wrapper of T013 (`gaussLinking_eq_of_family`);
* kernel invariance under translation and positive scaling.

No linking value is assumed anywhere in this module.
-/

namespace SST.FiniteCore

open SST.ThinTube MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Interval Topology

noncomputable section

/-- Coordinate vector in `ℝ³` (same basis as `Hopf.e0,e1,e2`). -/
def vec3 (x y z : ℝ) : Space :=
  x • Hopf.e0 + y • Hopf.e1 + z • Hopf.e2

@[simp] theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := by
  simp [vec3, Hopf.e0, Hopf.e1, Hopf.e2]

@[simp] theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := by
  simp [vec3, Hopf.e0, Hopf.e1, Hopf.e2]

@[simp] theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := by
  simp [vec3, Hopf.e0, Hopf.e1, Hopf.e2]

theorem space_ext_coords {u v : Space} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i
  fin_cases i <;> assumption

theorem vec3_eq_iff {x y z x' y' z' : ℝ} :
    vec3 x y z = vec3 x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : Space => v 0) h,
      by simpa using congrArg (fun v : Space => v 1) h,
      by simpa using congrArg (fun v : Space => v 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem eq_vec3 (u : Space) : u = vec3 (u 0) (u 1) (u 2) :=
  space_ext_coords (by simp) (by simp) (by simp)

theorem vec3_smul (c x y z : ℝ) : c • vec3 x y z = vec3 (c * x) (c * y) (c * z) :=
  space_ext_coords (by simp) (by simp) (by simp)

theorem vec3_add (x y z x' y' z' : ℝ) :
    vec3 x y z + vec3 x' y' z' = vec3 (x + x') (y + y') (z + z') :=
  space_ext_coords (by simp) (by simp) (by simp)

theorem vec3_sub (x y z x' y' z' : ℝ) :
    vec3 x y z - vec3 x' y' z' = vec3 (x - x') (y - y') (z - z') :=
  space_ext_coords (by simp) (by simp) (by simp)

theorem vec3_zero : vec3 0 0 0 = 0 :=
  space_ext_coords (by simp) (by simp) (by simp)

theorem contDiff_vec3 {n : WithTop ℕ∞} {f g h : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun q => vec3 (f q) (g q) (h q)) := by
  unfold vec3
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

theorem hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' : ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun u => vec3 (f u) (g u) (h u)) (vec3 f' g' h') t := by
  unfold vec3
  exact ((hf.smul_const Hopf.e0).add (hg.smul_const Hopf.e1)).add (hh.smul_const Hopf.e2)

theorem continuous_vec3 {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous (fun u => vec3 (f u) (g u) (h u)) := by
  unfold vec3
  exact ((hf.smul continuous_const).add (hg.smul continuous_const)).add
    (hh.smul continuous_const)

/-- Squared norm in coordinates. -/
theorem norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [Hopf.norm_sq_eq3]
  simp

/-! ### Closed cores from curves -/

/-- Closed `Core` traversing the `C¹` curve `X` on `[a,b]` once, with `X a = X b`. -/
def mkCore (X X' : ℝ → Space) (hd : ∀ t, HasDerivAt X (X' t) t) (hc : Continuous X')
    (a b : ℝ) (hcl : X a = X b) : Core where
  position s := X (a + (b - a) * s)
  tangent s := (b - a) • X' (a + (b - a) * s)
  continuous_position :=
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).comp
      (continuous_const.add (continuous_const.mul continuous_id))
  continuous_tangent :=
    (hc.comp (continuous_const.add (continuous_const.mul continuous_id))).const_smul (b - a)
  hasDerivAt s _ := by
    have h1 : HasDerivAt (fun s : ℝ => a + (b - a) * s) (b - a) s := by
      simpa using ((hasDerivAt_id' s).const_mul (b - a)).const_add a
    exact (hd _).scomp s h1
  closed := by simpa using hcl

@[simp] theorem mkCore_position (X X' : ℝ → Space) (hd : ∀ t, HasDerivAt X (X' t) t)
    (hc : Continuous X') (a b : ℝ) (hcl : X a = X b) (s : ℝ) :
    (mkCore X X' hd hc a b hcl).position s = X (a + (b - a) * s) := rfl

@[simp] theorem mkCore_tangent (X X' : ℝ → Space) (hd : ∀ t, HasDerivAt X (X' t) t)
    (hc : Continuous X') (a b : ℝ) (hcl : X a = X b) (s : ℝ) :
    (mkCore X X' hd hc a b hcl).tangent s = (b - a) • X' (a + (b - a) * s) := rfl

/-- `gaussLinking` only sees positions and tangents. -/
theorem gaussLinking_congr {C C' D D' : Core} (hp : C.position = C'.position)
    (ht : C.tangent = C'.tangent) (hp' : D.position = D'.position)
    (ht' : D.tangent = D'.tangent) : gaussLinking C D = gaussLinking C' D' := by
  simp only [gaussLinking, coreKernel, hp, ht, hp', ht']

/-- Gauss-kernel dependence on tangent scaling. -/
theorem gaussKernel_smul_both (x v y w : Space) (m n : ℝ) :
    gaussKernel x (m • v) y (n • w) = m * n * gaussKernel x v y w := by
  simp only [gaussKernel_eq_triple, WithLp.ofLp_smul, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead,
    Matrix.vecTail]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem gaussKernel_smul_left (x v y w : Space) (m : ℝ) :
    gaussKernel x (m • v) y w = m * gaussKernel x v y w := by
  simpa only [one_smul, mul_one] using gaussKernel_smul_both x v y w m 1

theorem gaussKernel_smul_right (x v y w : Space) (n : ℝ) :
    gaussKernel x v y (n • w) = n * gaussKernel x v y w := by
  simpa only [one_smul, one_mul] using gaussKernel_smul_both x v y w 1 n

theorem gaussKernel_zero_left (x y w : Space) : gaussKernel x 0 y w = 0 := by
  simpa using gaussKernel_smul_left x 0 y w 0

theorem gaussKernel_zero_right (x v y : Space) : gaussKernel x v y 0 = 0 := by
  simpa using gaussKernel_smul_right x v y 0 0

/-- The Gauss kernel is invariant under translations and positive dilations (positions scale
as `r`, tangents as `r`). -/
theorem gaussKernel_affine (c : Space) {r : ℝ} (hr : 0 < r) (x v y w : Space) :
    gaussKernel (c + r • x) (r • v) (c + r • y) (r • w) = gaussKernel x v y w := by
  rw [gaussKernel_eq_triple, gaussKernel_eq_triple]
  have hd : c + r • x - (c + r • y) = r • (x - y) := by
    rw [smul_sub]; abel
  rw [hd, norm_smul, Real.norm_of_nonneg hr.le]
  simp only [WithLp.ofLp_smul, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead,
    Matrix.vecTail]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hx : ‖x - y‖ ^ 3 ≠ 0 ∨ ‖x - y‖ = 0 := by
    by_cases h : ‖x - y‖ = 0
    · exact Or.inr h
    · exact Or.inl (pow_ne_zero 3 h)
  rcases hx with hx | hx
  · have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
    field_simp
  · have : x - y = 0 := norm_eq_zero.mp hx
    simp [this]

/-! ### Double-integral formula -/

theorem gaussLinking_iterated_of_continuousOn {C D : Core}
    (h : ContinuousOn (coreKernel C D) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    gaussLinking C D = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, coreKernel C D (s, t) := by
  change (∫ p, coreKernel C D p ∂parameterArea) = _
  rw [Hopf.parameterArea_eq_restrict_volume]
  exact Hopf.rectangle_integral_iterated zero_le_one zero_le_one h

/-- Kernel of a pair of curves, as a function of the two curve parameters. -/
def gk (X X' Y Y' : ℝ → Space) (τ σ : ℝ) : ℝ := gaussKernel (X τ) (X' τ) (Y σ) (Y' σ)

theorem continuous_gk {X X' Y Y' : ℝ → Space} (hX : Continuous X) (hX' : Continuous X')
    (hY : Continuous Y) (hY' : Continuous Y') (hne : ∀ τ σ, X τ ≠ Y σ) :
    Continuous (fun p : ℝ × ℝ => gk X X' Y Y' p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hcore : ContinuousAt
      (fun w : Space × Space × Space => biotSavartKernel w.1 w.2.1 w.2.2)
      (X p.1, X' p.1, Y p.2) := continuousAt_biotSavartKernel _ (hne p.1 p.2)
  have hargs : Continuous
      (fun q : ℝ × ℝ => (X q.1, X' q.1, Y q.2)) :=
    (hX.comp continuous_fst).prodMk ((hX'.comp continuous_fst).prodMk (hY.comp continuous_snd))
  exact (hcore.comp_of_eq hargs.continuousAt rfl).inner (hY'.comp continuous_snd).continuousAt

theorem gaussLinking_mkCore {X X' Y Y' : ℝ → Space} {hd : ∀ t, HasDerivAt X (X' t) t}
    {hc : Continuous X'} {he : ∀ t, HasDerivAt Y (Y' t) t} {hc' : Continuous Y'} {a b c d : ℝ}
    {hcl : X a = X b} {hcl' : Y c = Y d}
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, X (a + (b - a) * s) ≠ Y (c + (d - c) * t)) :
    gaussLinking (mkCore X X' hd hc a b hcl) (mkCore Y Y' he hc' c d hcl') =
      ∫ τ in a..b, ∫ σ in c..d, gk X X' Y Y' τ σ := by
  have hcont : ContinuousOn (coreKernel (mkCore X X' hd hc a b hcl) (mkCore Y Y' he hc' c d hcl'))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun z hz =>
    (continuousAt_coreKernel (hsep z.1 hz.1 z.2 hz.2)).continuousWithinAt
  rw [gaussLinking_iterated_of_continuousOn hcont]
  have hrow : ∀ s : ℝ, (∫ t in (0 : ℝ)..1,
      coreKernel (mkCore X X' hd hc a b hcl) (mkCore Y Y' he hc' c d hcl') (s, t)) =
      (b - a) * ∫ σ in c..d, gk X X' Y Y' (a + (b - a) * s) σ := by
    intro s
    have hker : ∀ t : ℝ,
        coreKernel (mkCore X X' hd hc a b hcl) (mkCore Y Y' he hc' c d hcl') (s, t) =
          (b - a) * ((d - c) * gk X X' Y Y' (a + (b - a) * s) ((d - c) * t + c)) := by
      intro t
      simp only [coreKernel, mkCore_position, mkCore_tangent, gk,
        gaussKernel_smul_both, add_comm c ((d - c) * t), mul_assoc]
    simp_rw [hker]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h := intervalIntegral.smul_integral_comp_mul_add
      (fun σ => gk X X' Y Y' (a + (b - a) * s) σ) (d - c) c (a := 0) (b := 1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at h
    rw [intervalIntegral.integral_const_mul]
    exact h
  simp_rw [hrow]
  have h := intervalIntegral.smul_integral_comp_mul_add
    (fun τ => ∫ σ in c..d, gk X X' Y Y' τ σ) (b - a) a (a := 0) (b := 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at h
  rw [intervalIntegral.integral_const_mul]
  simpa only [add_comm a ((b - a) * _)] using h

/-! ### Additivity over adjacent parameter intervals -/

theorem gaussLinking_mkCore_add {X X' Y Y' : ℝ → Space} {hd : ∀ t, HasDerivAt X (X' t) t}
    {hc : Continuous X'} {he : ∀ t, HasDerivAt Y (Y' t) t} {hc' : Continuous Y'} {a b e c d : ℝ}
    {hab : X a = X b} {hbe : X b = X e} {hae : X a = X e} {hcl' : Y c = Y d}
    (hne : ∀ τ σ, X τ ≠ Y σ) :
    gaussLinking (mkCore X X' hd hc a e hae) (mkCore Y Y' he hc' c d hcl') =
      gaussLinking (mkCore X X' hd hc a b hab) (mkCore Y Y' he hc' c d hcl') +
      gaussLinking (mkCore X X' hd hc b e hbe) (mkCore Y Y' he hc' c d hcl') := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => (he t).continuousAt
  have hK := continuous_gk hXc hc hYc hc' hne
  have hrow : Continuous (fun τ => ∫ σ in c..d, gk X X' Y Y' τ σ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ σ => gk X X' Y Y' τ σ) hK c d
  rw [gaussLinking_mkCore (fun s _ t _ => hne _ _), gaussLinking_mkCore (fun s _ t _ => hne _ _),
    gaussLinking_mkCore (fun s _ t _ => hne _ _)]
  rw [intervalIntegral.integral_add_adjacent_intervals (hrow.intervalIntegrable _ _)
    (hrow.intervalIntegrable _ _)]

/-- Shifting the start point of a periodic curve does not change the Gauss integral. -/
theorem gaussLinking_mkCore_periodic_shift {X X' Y Y' : ℝ → Space}
    {hd : ∀ t, HasDerivAt X (X' t) t} {hc : Continuous X'} {he : ∀ t, HasDerivAt Y (Y' t) t}
    {hc' : Continuous Y'} {c d p a a' b b' : ℝ} {hcl : X a = X b} {hcl2 : X a' = X b'}
    {hcl' : Y c = Y d} (hXp : Function.Periodic X p) (hX'p : Function.Periodic X' p)
    (hb : b = a + p) (hb' : b' = a' + p) (hne : ∀ τ σ, X τ ≠ Y σ) :
    gaussLinking (mkCore X X' hd hc a b hcl) (mkCore Y Y' he hc' c d hcl') =
      gaussLinking (mkCore X X' hd hc a' b' hcl2) (mkCore Y Y' he hc' c d hcl') := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => (he t).continuousAt
  have hK := continuous_gk hXc hc hYc hc' hne
  have hrow : Continuous (fun τ => ∫ σ in c..d, gk X X' Y Y' τ σ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ σ => gk X X' Y Y' τ σ) hK c d
  have hper : Function.Periodic (fun τ => ∫ σ in c..d, gk X X' Y Y' τ σ) p := by
    intro τ
    simp only [gk, hXp τ, hX'p τ]
  rw [gaussLinking_mkCore (fun s _ t _ => hne _ _), gaussLinking_mkCore (fun s _ t _ => hne _ _)]
  subst hb hb'
  exact hper.intervalIntegral_add_eq a a'

/-! ### One-parameter T013 wrapper -/

/-- T013 for two one-parameter families of explicit curves on closed parameter intervals.
Disjointness of the two traces is required on the whole open connected time set. -/
theorem gaussLinking_eq_of_family {Φ Φ' Ψ Ψ' : ℝ → ℝ → Space}
    {hd : ∀ μ t, HasDerivAt (Φ μ) (Φ' μ t) t} {hc : ∀ μ, Continuous (Φ' μ)}
    {he : ∀ μ t, HasDerivAt (Ψ μ) (Ψ' μ t) t} {hc' : ∀ μ, Continuous (Ψ' μ)}
    {a b c d : ℝ} {hcl : ∀ μ, Φ μ a = Φ μ b} {hcl' : ∀ μ, Ψ μ c = Ψ μ d}
    (hΦ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Φ q.1 q.2))
    (hΨ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Ψ q.1 q.2))
    {times : Set ℝ} (hT : IsOpen times) (hC : IsPreconnected times)
    (hsep : ∀ μ ∈ times, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ μ (a + (b - a) * s) ≠ Ψ μ (c + (d - c) * t))
    {μ₀ μ₁ : ℝ} (h0 : μ₀ ∈ times) (h1 : μ₁ ∈ times) :
    gaussLinking (mkCore (Φ μ₁) (Φ' μ₁) (hd μ₁) (hc μ₁) a b (hcl μ₁))
        (mkCore (Ψ μ₁) (Ψ' μ₁) (he μ₁) (hc' μ₁) c d (hcl' μ₁)) =
      gaussLinking (mkCore (Φ μ₀) (Φ' μ₀) (hd μ₀) (hc μ₀) a b (hcl μ₀))
        (mkCore (Ψ μ₀) (Ψ' μ₀) (he μ₀) (hc' μ₀) c d (hcl' μ₀)) := by
  have hmotion (F : ℝ → ℝ → Space) (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => F q.1 q.2))
      (a b : ℝ) :
      ContDiff ℝ 2 (fun q : ℝ × ℝ => F q.1 (a + (b - a) * q.2)) :=
    hF.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  exact gaussLinking_eq_of_smooth_deformation
    (C := fun μ => mkCore (Φ μ) (Φ' μ) (hd μ) (hc μ) a b (hcl μ))
    (D := fun μ => mkCore (Ψ μ) (Ψ' μ) (he μ) (hc' μ) c d (hcl' μ))
    (labels₁ := univ) (labels₂ := univ) hT hC isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (hmotion Φ hΦ a b).contDiffOn (hmotion Ψ hΨ c d).contDiffOn
    (fun μ hμ => Set.disjoint_left.mpr (by
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
      exact hsep μ hμ s hs t ht hEq.symm)) h0 h1

end

end SST.FiniteCore
