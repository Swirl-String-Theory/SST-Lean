import SST.FiniteCore.RubanMeridionalTools
import SST.FiniteCore.TorusRibbon
import SST.FiniteCore.TwistClosure.IntegerTwistSector

/-! T057: the poloidal sector action and its integer framing criterion. -/

namespace SST.FiniteCore

open MeasureTheory
open scoped InnerProductSpace Interval

noncomputable section

/-- Rotate a spatial vector about the torus axis. -/
def torusRotateZ (θ : ℝ) (v : EulerSpace3) : EulerSpace3 :=
  vec3 (Real.cos θ * v 0 - Real.sin θ * v 1)
    (Real.sin θ * v 0 + Real.cos θ * v 1) (v 2)

private theorem rotate_smul (θ a : ℝ) (v : EulerSpace3) :
    torusRotateZ θ (a • v) = a • torusRotateZ θ v := by
  simp only [torusRotateZ, PiLp.smul_apply, smul_eq_mul, vec3_smul, vec3_eq_iff]
  refine ⟨?_, ?_, trivial⟩ <;> ring

private theorem rotate_add (θ : ℝ) (u v : EulerSpace3) :
    torusRotateZ θ (u + v) = torusRotateZ θ u + torusRotateZ θ v := by
  simp only [torusRotateZ, PiLp.add_apply, vec3_add, vec3_eq_iff]
  refine ⟨?_, ?_, trivial⟩ <;> ring

private theorem rotate_sub (θ : ℝ) (u v : EulerSpace3) :
    torusRotateZ θ (u - v) = torusRotateZ θ u - torusRotateZ θ v := by
  simp only [torusRotateZ, PiLp.sub_apply, vec3_sub, vec3_eq_iff]
  refine ⟨?_, ?_, trivial⟩ <;> ring

/-- One positive poloidal sector subtends `2π/q` in the angular parameter. -/
def torusPoloidalSector (q : ℝ) : ℝ := 2 * Real.pi / q

private theorem poloidal_advance {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
    q * (t + torusPoloidalSector q) = q * t + 2 * Real.pi := by
  unfold torusPoloidalSector
  field_simp [hq]

private theorem rotate_polar (θ r z a : ℝ) :
    torusRotateZ θ (vec3 (r * Real.cos a) (r * Real.sin a) z) =
      vec3 (r * Real.cos (a + θ)) (r * Real.sin (a + θ)) z := by
  simp only [torusRotateZ, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    vec3_eq_iff, Real.cos_add, Real.sin_add]
  refine ⟨?_, ?_, trivial⟩ <;> ring

private theorem rotation_azimuth (p q t : ℝ) :
    torusAzimuth p (t + torusPoloidalSector q) =
      torusRotateZ (p * torusPoloidalSector q) (torusAzimuth p t) := by
  have hCoord (u : ℝ) :
      torusAzimuth p u = vec3 (-Real.sin (p * u)) (Real.cos (p * u)) 0 := by
    simp only [torusAzimuth, vec3, zero_smul, add_zero]
    rfl
  simp only [hCoord, mul_add, torusRotateZ, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    vec3_eq_iff, Real.cos_add, Real.sin_add]
  refine ⟨?_, ?_, trivial⟩ <;> ring

private theorem rotation_meridional {q : ℝ} (hq : q ≠ 0) (p t : ℝ) :
    torusMeridional p q (t + torusPoloidalSector q) =
      torusRotateZ (p * torusPoloidalSector q) (torusMeridional p q t) := by
  change vec3 (-Real.sin (q * (t + torusPoloidalSector q)) * Real.cos (p * (t + torusPoloidalSector q)))
      (-Real.sin (q * (t + torusPoloidalSector q)) * Real.sin (p * (t + torusPoloidalSector q)))
      (Real.cos (q * (t + torusPoloidalSector q))) =
    torusRotateZ _ (vec3 (-Real.sin (q * t) * Real.cos (p * t))
      (-Real.sin (q * t) * Real.sin (p * t)) (Real.cos (q * t)))
  rw [poloidal_advance hq, Real.sin_add_two_pi, Real.cos_add_two_pi, mul_add p, rotate_polar]

/-- Moving by one poloidal sector rotates the actual centerline about its axis. -/
theorem torusCenterline_poloidal_equivariant {q : ℝ} (hq : q ≠ 0) (p R0 b t : ℝ) :
    torusCenterline p q R0 b (t + torusPoloidalSector q) =
      torusRotateZ (p * torusPoloidalSector q) (torusCenterline p q R0 b t) := by
  change vec3 (R0 * (1 + b * Real.cos (q * (t + torusPoloidalSector q))) *
        Real.cos (p * (t + torusPoloidalSector q)))
      (R0 * (1 + b * Real.cos (q * (t + torusPoloidalSector q))) *
        Real.sin (p * (t + torusPoloidalSector q)))
      (R0 * b * Real.sin (q * (t + torusPoloidalSector q))) =
    torusRotateZ _ (vec3 (R0 * (1 + b * Real.cos (q * t)) * Real.cos (p * t))
      (R0 * (1 + b * Real.cos (q * t)) * Real.sin (p * t)) (R0 * b * Real.sin (q * t)))
  rw [poloidal_advance hq, Real.cos_add_two_pi, Real.sin_add_two_pi, mul_add p, rotate_polar]

private theorem rotation_normal {q : ℝ} (hq : q ≠ 0) (p t : ℝ) :
    torusNativeNormal p q (t + torusPoloidalSector q) =
      torusRotateZ (p * torusPoloidalSector q) (torusNativeNormal p q t) := by
  change vec3 (Real.cos (q * (t + torusPoloidalSector q)) * Real.cos (p * (t + torusPoloidalSector q)))
      (Real.cos (q * (t + torusPoloidalSector q)) * Real.sin (p * (t + torusPoloidalSector q)))
      (Real.sin (q * (t + torusPoloidalSector q))) =
    torusRotateZ _ (vec3 (Real.cos (q * t) * Real.cos (p * t))
      (Real.cos (q * t) * Real.sin (p * t)) (Real.sin (q * t)))
  rw [poloidal_advance hq, Real.cos_add_two_pi, Real.sin_add_two_pi, mul_add p, rotate_polar]

theorem torusCenterlineSpeed_poloidal_periodic {q : ℝ} (hq : q ≠ 0) (p b : ℝ) :
    Function.Periodic (torusCenterlineSpeed p q b) (torusPoloidalSector q) := by
  intro t
  simp only [torusCenterlineSpeed, torusCenterlineSpeedSq, poloidal_advance hq, Real.cos_add_two_pi]

/-- The native tangent, normal and binormal transform by the same rotation. -/
theorem torusNativeFrame_poloidal_equivariant {q R0 b : ℝ} (hq : q ≠ 0)
    (hR0 : 0 < R0) (hb : b ≠ 0) (p t : ℝ) :
    let d := torusPoloidalSector q
    let θ := p * d
    torusUnitTangent p q R0 b (t + d) = torusRotateZ θ (torusUnitTangent p q R0 b t) ∧
      torusNativeNormal p q (t + d) = torusRotateZ θ (torusNativeNormal p q t) ∧
      torusNativeBinormal p q R0 b (t + d) = torusRotateZ θ (torusNativeBinormal p q R0 b t) := by
  refine ⟨?_, rotation_normal hq p t, ?_⟩
  · simp only [torusUnitTangent, torusCenterlineVelocity_decompose,
      torusCenterlineSpeed_poloidal_periodic hq p b t, poloidal_advance hq,
      Real.cos_add_two_pi, rotation_azimuth, rotation_meridional hq, rotate_smul, rotate_add]
  · simp only [torusNativeBinormal_decompose hR0 hq hb,
      torusCenterlineSpeed_poloidal_periodic hq p b t, poloidal_advance hq,
      Real.cos_add_two_pi, rotation_azimuth, rotation_meridional hq, rotate_smul, rotate_sub]

theorem torusAngularPhase_sector_increment (q : ℝ) (m : ℤ) (t : ℝ) :
    (m : ℝ) * (t + torusPoloidalSector q) = (m : ℝ) * t + m * torusPoloidalSector q := by
  ring

/-- Phase proportional to arclength, normalized to `2πm` over the full turn. -/
def torusArclengthWindingPhase (p q b : ℝ) (m : ℤ) (t : ℝ) : ℝ :=
  ((m : ℝ) * (2 * Real.pi)) *
    (∫ u in (0 : ℝ)..t, torusCenterlineSpeed p q b u) /
      (∫ u in (0 : ℝ)..(2 * Real.pi), torusCenterlineSpeed p q b u)

/-- Exactly one of the `q` equal speed sectors contributes phase `2πm/q`. -/
theorem torusArclengthPhase_sector_increment {q : ℕ} (hq : q ≠ 0) {b : ℝ} (hb : b ≠ 0)
    (p : ℝ) (m : ℤ) (t : ℝ) :
    torusArclengthWindingPhase p q b m (t + torusPoloidalSector q) =
      torusArclengthWindingPhase p q b m t + m * torusPoloidalSector q := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  let f := torusCenterlineSpeed p q b
  let d := torusPoloidalSector q
  let T := 2 * Real.pi
  let L := ∫ u in (0 : ℝ)..T, f u
  let S := ∫ u in (0 : ℝ)..d, f u
  have hT : 0 < T := by dsimp [T]; positivity
  have hf : Continuous f := by unfold f torusCenterlineSpeed torusCenterlineSpeedSq; fun_prop
  have hpos (u : ℝ) : 0 < f u := torusCenterlineSpeed_pos hq' hb p u
  have hL : 0 < L := intervalIntegral.integral_pos hT hf.continuousOn
    (fun u _ => (hpos u).le) ⟨0, ⟨le_rfl, hT.le⟩, hpos 0⟩
  have hqD : (q : ℝ) * d = T := by dsimp [d, torusPoloidalSector, T]; field_simp [hq']
  have hPeriod : Function.Periodic f d := torusCenterlineSpeed_poloidal_periodic hq' p b
  have hRepeat : L = (q : ℝ) * S := by
    have h := hPeriod.intervalIntegral_add_zsmul_eq (q : ℤ) 0 (fun a z => hf.intervalIntegrable a z)
    simpa [L, S, zsmul_eq_mul, smul_eq_mul, hqD] using h
  have hAdd : (∫ u in (0 : ℝ)..t + d, f u) = (∫ u in (0 : ℝ)..t, f u) + S := by
    simpa [S] using hPeriod.intervalIntegral_add_eq_add 0 t (fun a z => hf.intervalIntegrable a z)
  change ((m : ℝ) * T) * (∫ u in (0 : ℝ)..t + d, f u) / L =
    ((m : ℝ) * T) * (∫ u in (0 : ℝ)..t, f u) / L + m * d
  rw [hAdd, ← hqD]
  field_simp [hL.ne']
  rw [hRepeat]
  ring

/-- The sector rotation belongs to the cyclic angle lattice exactly when
`q ∣ ℓ*m`. The angles are real lifts, so the integer witness includes full turns. -/
theorem torusSectorAngle_mem_cyclic_iff {q ℓ : ℕ} (hq : q ≠ 0) (hℓ : ℓ ≠ 0) (m : ℤ) :
    (∃ j : ℤ, (m : ℝ) * torusPoloidalSector q = (j : ℝ) * torusPoloidalSector ℓ) ↔
      (q : ℤ) ∣ (ℓ : ℤ) * m := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hℓ' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    unfold torusPoloidalSector at hj
    field_simp [hq', hℓ'] at hj
    have hc : (ℓ : ℝ) * (m : ℝ) = (q : ℝ) * (j : ℝ) := by
      linear_combination hj
    exact_mod_cast hc
  · rintro ⟨j, hj⟩
    have hc : (ℓ : ℝ) * (m : ℝ) = (q : ℝ) * (j : ℝ) := by exact_mod_cast hj
    refine ⟨j, ?_⟩
    unfold torusPoloidalSector
    field_simp [hq', hℓ']
    linear_combination hc

/-- When a phase gains one sector increment, the actual material normal
is equivariant exactly for integer windings divisible by `q`. -/
theorem torusPhaseNormal_poloidal_equivariant_iff {q : ℕ} (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb : b ≠ 0) (p : ℝ) (m : ℤ) (χ : ℝ → ℝ)
    (t : ℝ) (hχ : χ (t + torusPoloidalSector q) = χ t + m * torusPoloidalSector q) :
    torusPhaseNormal p q R0 b χ (t + torusPoloidalSector q) =
      torusRotateZ (p * torusPoloidalSector q) (torusPhaseNormal p q R0 b χ t) ↔ (q : ℤ) ∣ m := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  obtain ⟨_, hN, hB⟩ := torusNativeFrame_poloidal_equivariant hq' hR0 hb p t
  let u := torusNativeNormal p q (t + torusPoloidalSector q)
  let v := torusNativeBinormal p q R0 b (t + torusPoloidalSector q)
  let δ := (m : ℝ) * torusPoloidalSector q
  let a := χ t
  have huu : ⟪u, u⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one (norm_torusNativeNormal ..)
  have hvv : ⟪v, v⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one (norm_torusNativeBinormal hR0 hq' hb ..)
  have huv : ⟪u, v⟫_ℝ = 0 := inner_right_euclidCross_self _ _
  have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
  unfold torusPhaseNormal rotatedNormal
  rw [hχ, rotate_add, rotate_smul, rotate_smul, ← hN, ← hB]
  change Real.cos (a + δ) • u + Real.sin (a + δ) • v =
    Real.cos a • u + Real.sin a • v ↔ (q : ℤ) ∣ m
  have hLattice : (∃ j : ℤ, δ = (j : ℝ) * (2 * Real.pi)) ↔ (q : ℤ) ∣ m := by
    simpa [δ, torusPoloidalSector] using torusSectorAngle_mem_cyclic_iff hq (ℓ := 1) (by decide) m
  rw [← hLattice]
  constructor
  · intro h
    have hc := congrArg (fun z : EulerSpace3 => ⟪z, u⟫_ℝ) h
    have hs := congrArg (fun z : EulerSpace3 => ⟪z, v⟫_ℝ) h
    simp only [inner_add_left, real_inner_smul_left, huu, hvv, huv, hvu, mul_zero, mul_one,
      zero_add, add_zero] at hc hs
    have hCos : Real.cos δ = 1 := by
      rw [← show a + δ - a = δ by ring, Real.cos_sub, hc, hs]
      linarith [Real.sin_sq_add_cos_sq a]
    obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff δ).mp hCos
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, hj⟩
    rw [hj, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Exact cyclic stabilizer implies the sector criterion in both directions. -/
theorem torusSector_preserved_iff {q ℓ : ℕ} (hq : q ≠ 0) (hℓ : ℓ ≠ 0)
    {α : Type*} (profile : ℝ → α)
    (hExact : ∀ a, Function.Periodic profile a ↔ ∃ j : ℤ, a = (j : ℝ) * torusPoloidalSector ℓ)
    (m : ℤ) :
    Function.Periodic profile ((m : ℝ) * torusPoloidalSector q) ↔ (q : ℤ) ∣ (ℓ : ℤ) * m :=
  (hExact _).trans (torusSectorAngle_mem_cyclic_iff hq hℓ m)

/-- A contained cyclic subgroup gives sufficiency. -/
theorem torusSector_preserved_of_inclusion {q ℓ : ℕ} (hq : q ≠ 0) (hℓ : ℓ ≠ 0)
    {α : Type*} (profile : ℝ → α)
    (hSubgroup : ∀ j : ℤ, Function.Periodic profile ((j : ℝ) * torusPoloidalSector ℓ))
    {m : ℤ} (hm : (q : ℤ) ∣ (ℓ : ℤ) * m) :
    Function.Periodic profile ((m : ℝ) * torusPoloidalSector q) := by
  obtain ⟨j, hj⟩ := (torusSectorAngle_mem_cyclic_iff hq hℓ m).mpr hm
  exact hj.symm ▸ hSubgroup j

/-- An axisymmetric profile admits all winding sectors. -/
theorem torusSector_preserved_of_axisymmetric {α : Type*} (profile : ℝ → α)
    (hAxisymmetric : ∀ a, Function.Periodic profile a) (q : ℝ) (m : ℤ) :
    Function.Periodic profile ((m : ℝ) * torusPoloidalSector q) :=
  hAxisymmetric _

/-- Spacing of the allowed winding lattice for an exact finite cyclic stabilizer. -/
def torusWindingLatticeStep (q ℓ : ℕ) : ℤ := (q : ℤ) / (Nat.gcd q ℓ : ℤ)

theorem torusWindingLatticeStep_pos {q : ℕ} (hq : q ≠ 0) (ℓ : ℕ) :
    0 < torusWindingLatticeStep q ℓ := by
  let d := ((q : ℤ).gcd ℓ : ℤ)
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hd : 0 < d := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left (ℓ : ℤ) hq')
  have hqmul : (q : ℤ) / d * d = q := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have hqpos : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  change 0 < (q : ℤ) / d
  by_contra! h
  exact hqpos.not_ge (hqmul ▸ mul_nonpos_of_nonpos_of_nonneg h hd.le)

/-- Euclid cancellation reduces `q ∣ ℓ*m` to the integer winding lattice. -/
theorem torusWindingLattice_dvd_iff {q : ℕ} (hq : q ≠ 0) (ℓ : ℕ) (m : ℤ) :
    (q : ℤ) ∣ (ℓ : ℤ) * m ↔ torusWindingLatticeStep q ℓ ∣ m := by
  let d := ((q : ℤ).gcd ℓ : ℤ)
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hdNat := Int.gcd_pos_of_ne_zero_left (ℓ : ℤ) hq'
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr hdNat.ne'
  have hqmul : (q : ℤ) / d * d = q := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have hℓmul : (ℓ : ℤ) / d * d = ℓ := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
  have hCoprime : Int.gcd ((q : ℤ) / d) ((ℓ : ℤ) / d) = 1 :=
    Int.gcd_ediv_gcd_ediv_gcd hdNat
  change (q : ℤ) ∣ (ℓ : ℤ) * m ↔ ((q : ℤ) / d) ∣ m
  constructor
  · rintro ⟨j, hj⟩
    apply Int.dvd_of_dvd_mul_right_of_gcd_one _ hCoprime
    refine ⟨j, mul_right_cancel₀ hd ?_⟩
    calc
      ((ℓ : ℤ) / d * m) * d = ((ℓ : ℤ) / d * d) * m := by ring
      _ = (ℓ : ℤ) * m := by rw [hℓmul]
      _ = (q : ℤ) * j := hj
      _ = ((q : ℤ) / d * d) * j := by rw [hqmul]
      _ = ((q : ℤ) / d * j) * d := by ring
  · rintro ⟨j, hj⟩
    refine ⟨(ℓ : ℤ) / d * j, ?_⟩
    calc
      (ℓ : ℤ) * m = (ℓ : ℤ) * ((q : ℤ) / d * j) := by rw [hj]
      _ = ((ℓ : ℤ) / d * d) * ((q : ℤ) / d * j) := by
        exact congrArg (fun u : ℤ => u * ((q : ℤ) / d * j)) hℓmul.symm
      _ = ((q : ℤ) / d * d) * ((ℓ : ℤ) / d * j) := by ring
      _ = (q : ℤ) * ((ℓ : ℤ) / d * j) := by rw [hqmul]

/-- Conditional T053 energy selection on the established winding lattice. -/
theorem torusWindingLattice_unique_minimizer_iff {q : ℕ} (hq : q ≠ 0) (ℓ : ℕ)
    (E0 A B q0 : ℝ) (hB : 0 < B) (n : ℤ) :
    let d := (torusWindingLatticeStep q ℓ : ℝ)
    (∀ m : ℤ, m ≠ n → TwistClosure.affineEnergy E0 A B (q0 + (n : ℝ) * d) <
      TwistClosure.affineEnergy E0 A B (q0 + (m : ℝ) * d)) ↔
      |TwistClosure.continuousMinimizer A B - (q0 + (n : ℝ) * d)| < d / 2 :=
  TwistClosure.general_lattice_unique_minimizer_iff E0 A B q0 _ hB
    (by exact_mod_cast torusWindingLatticeStep_pos hq ℓ) n

/-- A midpoint of the conditional T053 energy gives exactly two adjacent minimizers. -/
theorem torusWindingLattice_midpoint_minimizers_iff {q : ℕ} (hq : q ≠ 0) (ℓ : ℕ)
    (E0 A B q0 : ℝ) (hB : 0 < B) (n m : ℤ)
    (hmid : let d := (torusWindingLatticeStep q ℓ : ℝ)
      TwistClosure.continuousMinimizer A B = q0 + (n : ℝ) * d + d / 2) :
    let d := (torusWindingLatticeStep q ℓ : ℝ)
    (∀ j : ℤ, TwistClosure.affineEnergy E0 A B (q0 + (m : ℝ) * d) ≤
      TwistClosure.affineEnergy E0 A B (q0 + (j : ℝ) * d)) ↔ m = n ∨ m = n + 1 :=
  TwistClosure.general_lattice_midpoint_minimizers_iff E0 A B q0 _ hB
    (by exact_mod_cast torusWindingLatticeStep_pos hq ℓ) n hmid m

end
end SST.FiniteCore
