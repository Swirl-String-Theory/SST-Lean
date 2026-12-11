import SST.FiniteCore.EnergyFunctional
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace SST.FiniteCore

open Filter Set
open scoped Topology

noncomputable section

def dimensionlessRadius (Γ v a : ℝ) : ℝ := a * v / |Γ|

def normalizedEnergy (A B ell y : ℝ) : ℝ :=
  A * (Real.log ell - Real.log y) + B + Real.pi / 2 * y ^ 2

theorem radiusEnergy_normalization {ρ Γ L A B v a : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ ≠ 0) (hL : 0 < L) (hv : 0 < v) (ha : 0 < a) :
    radiusEnergy ρ Γ L A B v a / (ρ * Γ ^ 2 * L) =
      normalizedEnergy A B (dimensionlessRadius Γ v L) (dimensionlessRadius Γ v a) := by
  have hAbs : |Γ| ≠ 0 := abs_ne_zero.mpr hΓ
  have hL' : 0 < dimensionlessRadius Γ v L := by unfold dimensionlessRadius; positivity
  have ha' : 0 < dimensionlessRadius Γ v a := by unfold dimensionlessRadius; positivity
  have hRatio : dimensionlessRadius Γ v L / dimensionlessRadius Γ v a = L / a := by
    unfold dimensionlessRadius
    field_simp
  unfold normalizedEnergy
  rw [← Real.log_div hL'.ne' ha'.ne', hRatio, radiusEnergy_log_ratio ρ Γ L A B v hL ha]
  unfold dimensionlessRadius
  rw [div_pow, sq_abs]
  field_simp

def contactRatio (D y : ℝ) : ℝ := 2 * y / (D - 2 * y)

def contactBarrier (D p y : ℝ) : ℝ := contactRatio D y ^ p

def contactEnergy (A B ell strength D p y : ℝ) : ℝ :=
  normalizedEnergy A B ell y + strength * contactBarrier D p y

/-- The legacy positive contact penalty has the same energy scale as the filament term. -/
def radiusEnergyWithContact (ρ Γ L A B v strength d p a : ℝ) : ℝ :=
  radiusEnergy ρ Γ L A B v a +
    (ρ * Γ ^ 2 * L) * (strength * (2 * a / (d - 2 * a)) ^ p)

theorem radiusEnergyWithContact_normalization {ρ Γ L A B v strength d p a : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ ≠ 0) (hL : 0 < L) (hv : 0 < v) (ha : 0 < a) :
    radiusEnergyWithContact ρ Γ L A B v strength d p a / (ρ * Γ ^ 2 * L) =
      contactEnergy A B (dimensionlessRadius Γ v L) strength
        (dimensionlessRadius Γ v d) p (dimensionlessRadius Γ v a) := by
  let k := v / |Γ|
  have hk : k ≠ 0 := div_ne_zero hv.ne' (abs_ne_zero.mpr hΓ)
  have hScale (x : ℝ) : dimensionlessRadius Γ v x = x * k := by
    simp only [dimensionlessRadius, k, div_eq_mul_inv, mul_assoc]
  have hNumerator : 2 * (a * k) = (2 * a) * k := by ring
  have hDenominator : d * k - 2 * (a * k) = (d - 2 * a) * k := by ring
  have hRatio : contactRatio (dimensionlessRadius Γ v d) (dimensionlessRadius Γ v a) =
      2 * a / (d - 2 * a) := by
    rw [contactRatio, hScale d, hScale a, hDenominator, hNumerator, mul_div_mul_right _ _ hk]
  have hScaleEnergy : ρ * Γ ^ 2 * L ≠ 0 := by positivity
  rw [radiusEnergyWithContact, add_div, radiusEnergy_normalization hρ hΓ hL hv ha,
    mul_comm (ρ * Γ ^ 2 * L), mul_div_cancel_right₀ _ hScaleEnergy, contactEnergy,
    contactBarrier, hRatio]

def contactSlope (A strength D p y : ℝ) : ℝ :=
  -A / y + Real.pi * y + strength * p * contactRatio D y ^ (p - 1) * (2 * D / (D - 2 * y) ^ 2)

private theorem gap_pos {D y : ℝ} (hy : y ∈ Ioo 0 (D / 2)) : 0 < D - 2 * y := by
  have := hy.2
  linarith

private theorem contactRatio_pos {D y : ℝ} (hy : y ∈ Ioo 0 (D / 2)) : 0 < contactRatio D y :=
  div_pos (mul_pos (by norm_num) hy.1) (gap_pos hy)

theorem hasDerivAt_contactBarrier {D p y : ℝ} (hy : y ∈ Ioo 0 (D / 2)) :
    HasDerivAt (contactBarrier D p)
      (p * contactRatio D y ^ (p - 1) * (2 * D / (D - 2 * y) ^ 2)) y := by
  have hNumerator := (hasDerivAt_id' y).const_mul (2 : ℝ)
  have hDenominator := (hasDerivAt_const y D).sub hNumerator
  have hRatio : HasDerivAt (contactRatio D) (2 * D / (D - 2 * y) ^ 2) y := by
    convert hNumerator.div hDenominator (gap_pos hy).ne' using 1 <;> try rfl
    change 2 * D / (D - 2 * y) ^ 2 =
      (2 * 1 * (D - 2 * y) - 2 * y * (0 - 2 * 1)) / (D - 2 * y) ^ 2
    congr 1
    ring
  exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl (contactRatio_pos hy).ne')).comp y hRatio

theorem hasDerivAt_contactEnergy (A B ell strength : ℝ) {D p y : ℝ} (hy : y ∈ Ioo 0 (D / 2)) :
    HasDerivAt (contactEnergy A B ell strength D p) (contactSlope A strength D p y) y := by
  have hLog := ((hasDerivAt_const y (Real.log ell)).sub (Real.hasDerivAt_log hy.1.ne')).const_mul A
  have hCore := ((hasDerivAt_id' y).pow 2).const_mul (Real.pi / 2)
  convert (((hLog.add_const B).add hCore).add ((hasDerivAt_contactBarrier (p := p) hy).const_mul strength))
    using 1
  all_goals first | rfl | (unfold contactSlope; ring)

private theorem contactRatio_mono {D : ℝ} (hD : 0 < D) :
    MonotoneOn (contactRatio D) (Ioo 0 (D / 2)) := by
  intro x hx y hy hxy
  apply (div_le_div_iff₀ (gap_pos hx) (gap_pos hy)).2
  nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hxy)]

private theorem barrierSlope_mono {D p : ℝ} (hD : 0 < D) (hp : 1 ≤ p) :
    MonotoneOn (fun y => p * contactRatio D y ^ (p - 1) * (2 * D / (D - 2 * y) ^ 2))
      (Ioo 0 (D / 2)) := by
  intro x hx y hy hxy
  have hPower := Real.rpow_le_rpow (contactRatio_pos hx).le (contactRatio_mono hD hx hy hxy)
    (sub_nonneg.mpr hp)
  have hDenom : (D - 2 * y) ^ 2 ≤ (D - 2 * x) ^ 2 := by
    have hgap : D - 2 * y ≤ D - 2 * x := by linarith
    exact pow_le_pow_left₀ (gap_pos hy).le hgap _
  have hInv : 2 * D / (D - 2 * x) ^ 2 ≤ 2 * D / (D - 2 * y) ^ 2 :=
    div_le_div_of_nonneg_left (show 0 ≤ 2 * D by positivity) (pow_pos (gap_pos hy) _) hDenom
  have hFraction : 0 ≤ 2 * D / (D - 2 * x) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hD.le) (sq_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hPower (by linarith)) hInv hFraction
    (mul_nonneg (by linarith) (Real.rpow_nonneg (contactRatio_pos hy).le _))

theorem contactBarrier_convexOn {D p : ℝ} (hD : 0 < D) (hp : 1 ≤ p) :
    ConvexOn ℝ (Ioo 0 (D / 2)) (contactBarrier D p) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioo _ _)
  · exact fun y hy => (hasDerivAt_contactBarrier (p := p) hy).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun y hy => (hasDerivAt_contactBarrier (p := p) hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx y hy hxy
    rw [(hasDerivAt_contactBarrier (p := p) hx).deriv, (hasDerivAt_contactBarrier (p := p) hy).deriv]
    exact barrierSlope_mono hD hp hx hy hxy

theorem contactSlope_strictMonoOn {A strength D p : ℝ}
    (hA : 0 < A) (hStrength : 0 ≤ strength) (hD : 0 < D) (hp : 1 ≤ p) :
    StrictMonoOn (contactSlope A strength D p) (Ioo 0 (D / 2)) := by
  intro x hx y hy hxy
  have hLog : -A / x ≤ -A / y := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hA.le hx.1 hxy.le
  have hCore := mul_lt_mul_of_pos_left hxy Real.pi_pos
  have hBarrier := mul_le_mul_of_nonneg_left (barrierSlope_mono hD hp hx hy hxy.le) hStrength
  unfold contactSlope
  simpa only [mul_assoc] using add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hLog hCore) hBarrier

theorem contactEnergy_strictConvexOn {A B ell strength D p : ℝ}
    (hA : 0 < A) (hStrength : 0 ≤ strength) (hD : 0 < D) (hp : 1 ≤ p) :
    StrictConvexOn ℝ (Ioo 0 (D / 2)) (contactEnergy A B ell strength D p) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _)
  · exact fun y hy => (hasDerivAt_contactEnergy A B ell strength (p := p) hy).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx y hy hxy
    rw [(hasDerivAt_contactEnergy A B ell strength (p := p) hx).deriv,
      (hasDerivAt_contactEnergy A B ell strength (p := p) hy).deriv]
    exact contactSlope_strictMonoOn hA hStrength hD hp hx hy hxy

private theorem scaledContactSlope {A strength D p y : ℝ} (hy : y ∈ Ioo 0 (D / 2)) :
    contactSlope A strength D p y * (y * (D - 2 * y) ^ 2) =
      (Real.pi * y ^ 2 - A) * (D - 2 * y) ^ 2 + (strength * p * y * (2 * D)) * contactRatio D y ^ (p - 1) := by
  let d := D - 2 * y
  have hd : d ^ 2 ≠ 0 := pow_ne_zero _ (gap_pos hy).ne'
  change (-A / y + Real.pi * y + strength * p * contactRatio D y ^ (p - 1) * (2 * D / d ^ 2)) *
    (y * d ^ 2) = _
  have hLog : -A / y * (y * d ^ 2) = -A * d ^ 2 := by
    rw [← mul_assoc, div_mul_cancel₀ _ hy.1.ne']
  have hContact :
      strength * p * contactRatio D y ^ (p - 1) * (2 * D / d ^ 2) * (y * d ^ 2) =
        (strength * p * y * (2 * D)) * contactRatio D y ^ (p - 1) := by
    calc
      _ = (strength * p * contactRatio D y ^ (p - 1) * y) * ((2 * D / d ^ 2) * d ^ 2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd]; ring
  rw [add_mul, add_mul, hLog, hContact]
  change -A * d ^ 2 + Real.pi * y * (y * d ^ 2) + _ = (Real.pi * y ^ 2 - A) * d ^ 2 + _
  ring

private theorem contactSlope_bracket {A strength D p : ℝ}
    (hA : 0 < A) (hStrength : 0 < strength) (hD : 0 < D) (hp : 1 ≤ p) :
    ∃ a b, a ∈ Ioo 0 (D / 2) ∧ b ∈ Ioo 0 (D / 2) ∧ a ≤ b ∧
      contactSlope A strength D p a < 0 ∧ 0 < contactSlope A strength D p b := by
  let F (y : ℝ) := (Real.pi * y ^ 2 - A) * (D - 2 * y) ^ 2 + strength * p * y * (2 * D)
  have hF : Continuous F := by unfold F; fun_prop
  have hF0 : F 0 < 0 := by
    have h : 0 < A * D ^ 2 := by positivity
    simpa [F, neg_mul] using neg_neg_of_pos h
  have hF1 : 0 < F (D / 2) := by
    have hGap : D - 2 * (D / 2) = 0 := by ring
    have hP : 0 < p := by linarith
    simp only [F, hGap, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    positivity
  have hQuarter : 0 < D / 4 := by positivity
  have hHalf : D / 4 < D / 2 := by linarith
  have hLeft : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 (D / 4) ∧ F y < 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hQuarter),
      (hF.continuousAt.eventually_lt continuousAt_const hF0).filter_mono nhdsWithin_le_nhds] with y h0 h1 h2
    exact ⟨⟨h0, h1⟩, h2⟩
  have hRight : ∀ᶠ y in 𝓝[<] (D / 2), y ∈ Ioo (D / 4) (D / 2) ∧ 0 < F y := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hHalf), self_mem_nhdsWithin,
      (continuousAt_const.eventually_lt hF.continuousAt hF1).filter_mono nhdsWithin_le_nhds] with y h0 h1 h2
    exact ⟨⟨h0, h1⟩, h2⟩
  obtain ⟨a, ha, hFa⟩ := hLeft.exists
  obtain ⟨b, hb, hFb⟩ := hRight.exists
  have ha' : a ∈ Ioo 0 (D / 2) := ⟨ha.1, ha.2.trans hHalf⟩
  have hb' : b ∈ Ioo 0 (D / 2) := ⟨hQuarter.trans hb.1, hb.2⟩
  have hpa : contactRatio D a ^ (p - 1) ≤ 1 := by
    have hRatio : contactRatio D a ≤ 1 := by
      apply (div_le_iff₀ (gap_pos ha')).2
      have := ha.2
      linarith
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (contactRatio_pos ha').le hRatio (sub_nonneg.mpr hp)
  have hpb : 1 ≤ contactRatio D b ^ (p - 1) := by
    apply Real.one_le_rpow _ (sub_nonneg.mpr hp)
    apply (le_div_iff₀ (gap_pos hb')).2
    have := hb.1
    linarith
  have hCoeff (x : ℝ) (hx : x ∈ Ioo 0 (D / 2)) : 0 ≤ strength * p * x * (2 * D) :=
    le_of_lt (by positivity [hx.1, show 0 < p by linarith])
  refine ⟨a, b, ha', hb', (ha.2.trans hb.1).le, ?_, ?_⟩
  · have hScaled : contactSlope A strength D p a * (a * (D - 2 * a) ^ 2) < 0 := by
      rw [scaledContactSlope ha']
      exact (add_le_add (le_refl _) (mul_le_of_le_one_right (hCoeff a ha') hpa)).trans_lt hFa
    exact neg_of_mul_neg_left hScaled (mul_nonneg ha'.1.le (sq_nonneg _))
  · have hScaled : 0 < contactSlope A strength D p b * (b * (D - 2 * b) ^ 2) := by
      rw [scaledContactSlope hb']
      exact hFb.trans_le (add_le_add (le_refl _) (le_mul_of_one_le_right (hCoeff b hb') hpb))
    exact (mul_pos_iff_of_pos_right (mul_pos hb'.1 (pow_pos (gap_pos hb') _))).1 hScaled

theorem contactEnergy_unique_stationary {A B ell strength D p : ℝ}
    (hA : 0 < A) (hStrength : 0 < strength) (hD : 0 < D) (hp : 1 ≤ p) :
    ∃! y, y ∈ Ioo 0 (D / 2) ∧ deriv (contactEnergy A B ell strength D p) y = 0 := by
  obtain ⟨a, b, ha, hb, hab, hsA, hsB⟩ := contactSlope_bracket hA hStrength hD hp
  have hSub : Icc a b ⊆ Ioo 0 (D / 2) := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt hb.2⟩
  have hCont : ContinuousOn (contactSlope A strength D p) (Icc a b) := by
    intro x hx
    have hpos := hSub hx
    have hDen : (D - 2 * x) ^ 2 ≠ 0 := pow_ne_zero _ (gap_pos hpos).ne'
    have hBase : contactRatio D x ≠ 0 ∨ 0 ≤ p - 1 := Or.inr (sub_nonneg.mpr hp)
    apply ContinuousAt.continuousWithinAt
    unfold contactSlope contactRatio
    fun_prop (disch := first | exact hpos.1.ne' | exact (gap_pos hpos).ne' | exact hDen | exact hBase)
  obtain ⟨y, hy, hzero⟩ := intermediate_value_Icc hab hCont (show 0 ∈ Icc _ _ from ⟨hsA.le, hsB.le⟩)
  have hy' := hSub hy
  refine ⟨y, ⟨hy', (hasDerivAt_contactEnergy A B ell strength hy').deriv.trans hzero⟩, ?_⟩
  intro x hx
  have hxzero := (hasDerivAt_contactEnergy A B ell strength hx.1).deriv.symm.trans hx.2
  exact (contactSlope_strictMonoOn hA hStrength.le hD hp).injOn hx.1 hy' (hxzero.trans hzero.symm)

theorem contactEnergy_unique_minimum {A B ell strength D p : ℝ}
    (hA : 0 < A) (hStrength : 0 < strength) (hD : 0 < D) (hp : 1 ≤ p) :
    ∃! y, y ∈ Ioo 0 (D / 2) ∧ IsMinOn (contactEnergy A B ell strength D p) (Ioo 0 (D / 2)) y := by
  obtain ⟨y, hy, _⟩ := contactEnergy_unique_stationary (B := B) (ell := ell) hA hStrength hD hp
  have hConv := contactEnergy_strictConvexOn (B := B) (ell := ell) hA hStrength.le hD hp
  have hd := hasDerivAt_contactEnergy A B ell strength (p := p) hy.1
  have hz := hd.deriv.symm.trans hy.2
  rw [hz] at hd
  have hInterior : y ∈ interior (Ioo 0 (D / 2)) := by
    rw [interior_Ioo]
    exact hy.1
  have hMin := hConv.convexOn.isMinOn_of_rightDeriv_eq_zero hInterior
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
  exact ⟨y, ⟨hy.1, hMin⟩, fun x hx => hConv.eq_of_isMinOn hx.2 hMin hx.1 hy.1⟩

/-- Subtract the tangent line of a barrier at a specified anchor. -/
def shiftFree (g : ℝ → ℝ) (anchor y : ℝ) : ℝ :=
  g y - g anchor - deriv g anchor * (y - anchor)

theorem shiftFree_zero (g : ℝ → ℝ) (anchor : ℝ) : shiftFree g anchor anchor = 0 := by
  simp [shiftFree]

theorem shiftFree_hasDerivAt_zero {g : ℝ → ℝ} {a : ℝ} (h : DifferentiableAt ℝ g a) :
    HasDerivAt (shiftFree g a) 0 a := by
  have hAffine : HasDerivAt (fun y => deriv g a * (y - a)) (deriv g a) a := by
    simpa only [mul_one] using (((hasDerivAt_id' a).sub_const a).const_mul (deriv g a))
  convert (h.hasDerivAt.sub_const (g a)).sub hAffine using 1 <;> first | rfl | simp only [sub_self]

theorem shiftFree_nonneg {g : ℝ → ℝ} {s : Set ℝ} {a y : ℝ} (hConvex : ConvexOn ℝ s g)
    (ha : a ∈ s) (hy : y ∈ s) (hd : DifferentiableAt ℝ g a) :
    0 ≤ shiftFree g a y := by
  rcases lt_trichotomy a y with hlt | rfl | hgt
  · have h := hConvex.deriv_le_slope ha hy hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h
    unfold shiftFree
    linarith
  · simp [shiftFree_zero]
  · have h := hConvex.slope_le_deriv hy ha hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h
    unfold shiftFree
    linarith

theorem shiftFree_contact_nonneg {D p a y : ℝ} (hD : 0 < D) (hp : 1 ≤ p)
    (ha : a ∈ Ioo 0 (D / 2)) (hy : y ∈ Ioo 0 (D / 2)) :
    0 ≤ shiftFree (contactBarrier D p) a y :=
  shiftFree_nonneg (contactBarrier_convexOn hD hp) ha hy (hasDerivAt_contactBarrier (p := p) ha).differentiableAt

theorem shiftFree_add_preserves_minimum {f g : ℝ → ℝ} {s : Set ℝ} {a strength : ℝ}
    (hMin : IsMinOn f s a) (hConvex : ConvexOn ℝ s g) (ha : a ∈ s)
    (hd : DifferentiableAt ℝ g a) (hStrength : 0 ≤ strength) :
    IsMinOn (fun y => f y + strength * shiftFree g a y) s a := by
  intro y hy
  change f a + strength * shiftFree g a a ≤ f y + strength * shiftFree g a y
  rw [shiftFree_zero, mul_zero, add_zero]
  exact (hMin hy).trans (le_add_of_nonneg_right
    (mul_nonneg hStrength (shiftFree_nonneg hConvex ha hy hd)))

end
end SST.FiniteCore
