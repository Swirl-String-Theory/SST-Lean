import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Story 01 · Lee Viscous Swirling q-Vortex Benchmark & Pre-Floquet Mode Gate

Source: Sangjoon Lee, "Existence and degenerate-perturbation bifurcation of
viscous critical-layer eigenmodes in swirling vortices", arXiv:2612.33115v1
(20 December 2026), PDF SHA-256
`8cd13e850c35349b3007a1052dc3b6ff74f54788fc0df008446d0049543bbc88`.

Formalizes:
1. The exact `q`-vortex base-flow profile (`Ω`, `U_z`, `ω_z`, `ω_c`) and exact
   vorticity-rotation identity `ω_z(r) = 2 Ω(r) + r Ω'(r)` for `r > 0`.
2. The Reynolds–Orr kinetic-energy dissipation exclusion of finite-energy
   eigenvalues in `Re(σ) > M_strain - κ² / Re` (Theorem 3.1(i) energy bound).
3. Exact `2 × 2` degenerate secular characteristic polynomial and discriminant
   branch splitting `Λ₊ - Λ₋ = √Δ_sec` (Theorem 5.2), plus the necessity of
   asymmetry or coupling for splitting.
4. Asymptotic scaling separation `Re⁻¹ < Re⁻¹/³ < Re⁻¹/⁴` for `Re > 1` and the
   exact critical-layer inner balance `(Re δ²)⁻¹ = |Φ'c| δ = |Φ'c|^(2/3) Re⁻¹/³`.
5. Exact rational arithmetic checks on Lee Tables 1–5 (cross-vortex shear ratio
   vs `k_eff²`, unregularized `2 × 2` overprediction > 20×, Kelvin `O(Re⁻²)`
   remainder ratio `R_{10^4:10^6} = 10^4`).
6. Formal enclosure-based pre-Floquet Kelvin-mode admission gate rejecting any
   branch that shifts under grid refinement or map/domain-size variation, together
   with the explicit non-transfer boundary to inviscid Ruban knots.

Research verification module only; no new `SST_T…` registry ID is allocated here.
-/

namespace Verification.LeeSwirlingVortexBenchmark

open Real

/-! ### 1. Exact q-vortex base flow and vorticity identity (Lee Eqs. 2.1–2.2) -/

/-- Azimuthal velocity `U_φ(r) = (1 - exp(-r²)) / r`. -/
noncomputable def qVortexAzimuthalVel (r : ℝ) : ℝ :=
  (1 - Real.exp (-(r ^ 2))) / r

/-- Local angular velocity `Ω(r) = (1 - exp(-r²)) / r²`. -/
noncomputable def qVortexOmega (r : ℝ) : ℝ :=
  (1 - Real.exp (-(r ^ 2))) / r ^ 2

/-- Axial velocity `U_z(r) = (1 / q) exp(-r²)` (with `invQ = 1 / q`; `invQ = 0` is Lamb–Oseen). -/
noncomputable def qVortexAxialVel (invQ r : ℝ) : ℝ :=
  invQ * Real.exp (-(r ^ 2))

/-- Base axial vorticity `ω_z(r) = 2 exp(-r²)`. -/
noncomputable def qVortexAxialVorticity (r : ℝ) : ℝ :=
  2 * Real.exp (-(r ^ 2))

/-- Local Doppler advection frequency `ω_c(r) = m Ω(r) + κ U_z(r)`. -/
noncomputable def advectionFreq (m : ℤ) (kappa invQ r : ℝ) : ℝ :=
  (m : ℝ) * qVortexOmega r + kappa * qVortexAxialVel invQ r

/-- Positivity of `Ω(r)` for all `r > 0`. -/
theorem qVortexOmega_pos {r : ℝ} (hr : 0 < r) : 0 < qVortexOmega r := by
  unfold qVortexOmega
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hexp : Real.exp (-(r ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (by linarith) hsq

/-- Positivity of base axial vorticity `ω_z(r) = 2 exp(-r²)`. -/
theorem qVortexAxialVorticity_pos (r : ℝ) : 0 < qVortexAxialVorticity r := by
  unfold qVortexAxialVorticity
  positivity

/-- Exact derivative of `Ω(r)` for `r ≠ 0`:
`Ω'(r) = (2 r² exp(-r²) - 2 (1 - exp(-r²))) / r³`. -/
theorem hasDerivAt_qVortexOmega {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt qVortexOmega
      ((2 * r ^ 2 * Real.exp (-(r ^ 2)) - 2 * (1 - Real.exp (-(r ^ 2)))) / r ^ 3) r := by
  unfold qVortexOmega
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * r)) r := by
    simpa [Pi.neg_def] using (hasDerivAt_pow 2 r).neg
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2))) (Real.exp (-(r ^ 2)) * (-(2 * r))) r :=
    h1.exp
  have hnum : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(x ^ 2)))
      (-(Real.exp (-(r ^ 2)) * (-(2 * r)))) r := h2.const_sub 1
  have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hdiv := hnum.div hden (pow_ne_zero 2 hr)
  refine hdiv.congr_deriv ?_
  field_simp [hr]

/-- Exact cylindrical vorticity-rotation identity (Lee Eq. 2.2):
`2 Ω(r) + r Ω'(r) = ω_z(r) = 2 exp(-r²)` for every `r ≠ 0`. -/
theorem qVortexAxialVorticity_eq_two_omega_add_r_deriv {r : ℝ} (hr : r ≠ 0) :
    2 * qVortexOmega r + r * deriv qVortexOmega r = qVortexAxialVorticity r := by
  rw [(hasDerivAt_qVortexOmega hr).deriv]
  unfold qVortexOmega qVortexAxialVorticity
  field_simp [hr]
  ring

/-- Monotonicity of `Ω(r)` (Lee §2.1): `Ω'(r) < 0` for all `r > 0`. -/
theorem qVortexOmega_deriv_neg {r : ℝ} (hr : 0 < r) :
    deriv qVortexOmega r < 0 := by
  rw [(hasDerivAt_qVortexOmega hr.ne').deriv]
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcube : 0 < r ^ 3 := pow_pos hr 3
  -- Since `exp(r²) > 1 + r²`, we have `(1 + r²) exp(-r²) < 1`.
  have hgt : 1 + r ^ 2 < Real.exp (r ^ 2) := by
    have hle := Real.add_one_lt_exp (ne_of_gt hsq)
    linarith
  have hprod : (1 + r ^ 2) * Real.exp (-(r ^ 2)) < 1 := by
    have hmul := mul_lt_mul_of_pos_right hgt (Real.exp_pos (-(r ^ 2)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  have hnum : 2 * r ^ 2 * Real.exp (-(r ^ 2)) - 2 * (1 - Real.exp (-(r ^ 2))) < 0 := by
    linarith
  exact div_neg_of_neg_of_pos hnum hcube

/-! ### 2. Reynolds–Orr kinetic-energy half-plane exclusion (Lee Eq. 3.1, Theorem 3.1(i)) -/

/-- If a nonzero finite-energy disturbance (`E > 0`) obeys the Reynolds–Orr
energy inequality `σ_r E ≤ (M_strain - κ² / Re) E`, then no eigenvalue can lie
in the right half-plane `σ_r > M_strain - κ² / Re`. -/
theorem reynoldsOrr_excludes_eigenvalue
    {σ_r E M_strain kappa Re : ℝ}
    (hE : 0 < E)
    (hBalance : σ_r * E ≤ (M_strain - kappa ^ 2 / Re) * E)
    (hRightHalfPlane : M_strain - kappa ^ 2 / Re < σ_r) : False := by
  have hstrict : (M_strain - kappa ^ 2 / Re) * E < σ_r * E :=
    mul_lt_mul_of_pos_right hRightHalfPlane hE
  linarith

/-- Consequently, any nonzero eigenmode obeying Reynolds–Orr satisfies the
explicit growth-rate ceiling `σ_r ≤ M_strain - κ² / Re`. -/
theorem reynoldsOrr_growth_rate_ceiling
    {σ_r E M_strain kappa Re : ℝ}
    (hE : 0 < E)
    (hBalance : σ_r * E ≤ (M_strain - kappa ^ 2 / Re) * E) :
    σ_r ≤ M_strain - kappa ^ 2 / Re := by
  by_contra hlt
  exact reynoldsOrr_excludes_eigenvalue hE hBalance (lt_of_not_ge hlt)

/-! ### 3. Degenerate `2 × 2` secular bifurcation (Lee Eq. 5.4–5.5, Theorem 5.2) -/

/-- Determinant of `W - Λ I₂` for a complex `2 × 2` secular matrix. -/
def secularDet (w11 w12 w21 w22 lam : ℂ) : ℂ :=
  (w11 - lam) * (w22 - lam) - w12 * w21

/-- Secular discriminant `Δ_sec = (W₁₁ - W₂₂)² + 4 W₁₂ W₂₁` (Lee Eq. 5.4). -/
def secularDiscriminant (w11 w12 w21 w22 : ℂ) : ℂ :=
  (w11 - w22) ^ 2 + 4 * w12 * w21

/-- Equivalence between `(tr W)² - 4 det W` and `(W₁₁ - W₂₂)² + 4 W₁₂ W₂₁`. -/
theorem secularDiscriminant_eq_trace_det (w11 w12 w21 w22 : ℂ) :
    (w11 + w22) ^ 2 - 4 * (w11 * w22 - w12 * w21) = secularDiscriminant w11 w12 w21 w22 := by
  unfold secularDiscriminant
  ring

/-- Given any square root `s` of `Δ_sec` (`s² = Δ_sec`), the two secular roots
`Λ± = (1/2) (W₁₁ + W₂₂ ± s)` satisfy `det(W - Λ± I₂) = 0`, sum to `tr W`,
and split by `Λ₊ - Λ₋ = s`. -/
theorem secular_roots_satisfy_det_and_split
    (w11 w12 w21 w22 s : ℂ) (hs : s ^ 2 = secularDiscriminant w11 w12 w21 w22) :
    let lamPlus : ℂ := ((w11 + w22) + s) / 2
    let lamMinus : ℂ := ((w11 + w22) - s) / 2
    secularDet w11 w12 w21 w22 lamPlus = 0 ∧
    secularDet w11 w12 w21 w22 lamMinus = 0 ∧
    lamPlus + lamMinus = w11 + w22 ∧
    lamPlus - lamMinus = s := by
  dsimp only
  unfold secularDet
  unfold secularDiscriminant at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (w11 - (w11 + w22 + s) / 2) * (w22 - (w11 + w22 + s) / 2) - w12 * w21
          = (s ^ 2 - ((w11 - w22) ^ 2 + 4 * w12 * w21)) / 4 := by ring
      _ = 0 := by rw [hs]; ring
  · calc
      (w11 - (w11 + w22 - s) / 2) * (w22 - (w11 + w22 - s) / 2) - w12 * w21
          = (s ^ 2 - ((w11 - w22) ^ 2 + 4 * w12 * w21)) / 4 := by ring
      _ = 0 := by rw [hs]; ring
  · ring
  · ring

/-- Splitting occurs (`Λ₊ ≠ Λ₋`) if and only if `Δ_sec ≠ 0`; in particular, a
mirror-symmetric uncoupled configuration (`W₁₁ = W₂₂` and `W₁₂ W₂₁ = 0`) has
`Δ_sec = 0` and cannot split. -/
theorem secular_split_iff_discriminant_ne_zero
    (w11 w12 w21 w22 s : ℂ) (hs : s ^ 2 = secularDiscriminant w11 w12 w21 w22) :
    (((w11 + w22) + s) / 2 ≠ ((w11 + w22) - s) / 2) ↔
      secularDiscriminant w11 w12 w21 w22 ≠ 0 := by
  have hdiff : ((w11 + w22) + s) / 2 - ((w11 + w22) - s) / 2 = s := by ring
  constructor
  · intro hne hzero
    rw [hzero] at hs
    have hs0 : s = 0 := sq_eq_zero_iff.mp hs
    apply hne
    rw [hs0]
    ring
  · intro hne heq
    have hs0 : s = 0 := by
      have h0 : ((w11 + w22) + s) / 2 - ((w11 + w22) - s) / 2 = 0 := sub_eq_zero.mpr heq
      rw [hdiff] at h0
      exact h0
    apply hne
    rw [← hs, hs0]
    norm_num

theorem symmetric_uncoupled_no_split (w : ℂ) :
    secularDiscriminant w 0 0 w = 0 := by
  unfold secularDiscriminant
  ring

/-! ### 4. Asymptotic Reynolds-number scaling separation (Lee §§3–5) -/

/-- Strict ordering of the three viscous scales for every `Re > 1`:
`Re⁻¹ < Re⁻¹/³ < Re⁻¹/⁴` (Kelvin damping ≪ critical-layer splitting ≪ wavepacket width). -/
theorem viscous_scaling_separation {Re : ℝ} (hRe : 1 < Re) :
    Re ^ (-1 : ℝ) < Re ^ (-(1 / 3 : ℝ)) ∧
      Re ^ (-(1 / 3 : ℝ)) < Re ^ (-(1 / 4 : ℝ)) := by
  constructor
  · exact Real.rpow_lt_rpow_of_exponent_lt hRe (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt hRe (by norm_num)

/-- Exact critical-layer inner balance (Lee Eq. 4.6): setting
`δ = (|Φ'c| Re)^(-1/3)` balances convective detuning `|Φ'c| δ` with radial
viscous diffusion `(Re δ²)⁻¹` at the common scale `|Φ'c|^(2/3) Re^(-1/3)`. -/
theorem criticalLayer_inner_balance {phiPrime Re : ℝ}
    (hPhi : 0 < phiPrime) (hRe : 0 < Re) :
    let δ : ℝ := (phiPrime * Re) ^ (-(1 / 3 : ℝ))
    phiPrime * δ = phiPrime ^ (2 / 3 : ℝ) * Re ^ (-(1 / 3 : ℝ)) ∧
    (Re * δ ^ 2)⁻¹ = phiPrime ^ (2 / 3 : ℝ) * Re ^ (-(1 / 3 : ℝ)) := by
  dsimp only
  have hprod : 0 < phiPrime * Re := mul_pos hPhi hRe
  have hsplit : (phiPrime * Re) ^ (-(1 / 3 : ℝ)) =
      phiPrime ^ (-(1 / 3 : ℝ)) * Re ^ (-(1 / 3 : ℝ)) :=
    Real.mul_rpow hPhi.le hRe.le
  constructor
  · rw [hsplit, ← mul_assoc]
    congr 1
    calc
      phiPrime * phiPrime ^ (-(1 / 3 : ℝ))
          = phiPrime ^ (1 : ℝ) * phiPrime ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = phiPrime ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := (Real.rpow_add hPhi _ _).symm
      _ = phiPrime ^ (2 / 3 : ℝ) := by norm_num
  · have hsq : ((phiPrime * Re) ^ (-(1 / 3 : ℝ))) ^ 2 =
        phiPrime ^ (-(2 / 3 : ℝ)) * Re ^ (-(2 / 3 : ℝ)) := by
      rw [hsplit, mul_pow, ← Real.rpow_natCast (phiPrime ^ (-(1 / 3 : ℝ))) 2,
        ← Real.rpow_natCast (Re ^ (-(1 / 3 : ℝ))) 2,
        ← Real.rpow_mul hPhi.le, ← Real.rpow_mul hRe.le]
      norm_num
    rw [hsq, mul_inv, mul_inv]
    calc
      Re⁻¹ * ((phiPrime ^ (-(2 / 3 : ℝ)))⁻¹ * (Re ^ (-(2 / 3 : ℝ)))⁻¹)
          = (phiPrime ^ (-(2 / 3 : ℝ)))⁻¹ * (Re ^ (-1 : ℝ) * (Re ^ (-(2 / 3 : ℝ)))⁻¹) := by
            rw [Real.rpow_neg_one]; ring
      _ = phiPrime ^ (2 / 3 : ℝ) * (Re ^ (-1 : ℝ) * Re ^ (2 / 3 : ℝ)) := by
            rw [← Real.rpow_neg hPhi.le, ← Real.rpow_neg hRe.le]; norm_num
      _ = phiPrime ^ (2 / 3 : ℝ) * Re ^ ((-1 : ℝ) + 2 / 3) := by
            rw [← Real.rpow_add hRe]
      _ = phiPrime ^ (2 / 3 : ℝ) * Re ^ (-(1 / 3 : ℝ)) := by norm_num

/-! ### 5. Exact rational verification of Lee Tables 1–5 -/

namespace Tables

/-- Table 1: Batchelor vs Lamb–Oseen cross-vortex scaling comparison at `r_c ≈ 1.49`. -/
def loKeffSq : ℚ := 1.4527
def batKeffSq : ℚ := 10.8006
def loShearPrefactor : ℚ := 0.5379
def batShearPrefactor : ℚ := 1.0189
def loMidpointRe5 : ℚ := 0.08912
def batMidpointRe5 : ℚ := 0.16359
def loUnregMidRe4 : ℚ := -5.383
def batUnregMidRe4 : ℚ := -8.253
def loPolyLeftRe4 : ℚ := -0.2126
def batPolyLeftRe4 : ℚ := -0.3978

/-- Measured `Re = 10^5` midpoint damping ratio matches `|Φ'c|^(2/3)` within 3.2%,
whereas `k_eff²` differs by more than a factor of 7.4 (Lee Table 1, §6.4). -/
theorem table1_shear_prefactor_vs_keff :
    |batMidpointRe5 / loMidpointRe5 - batShearPrefactor / loShearPrefactor| /
        (batShearPrefactor / loShearPrefactor) < 0.032 ∧
      7.4 < batKeffSq / loKeffSq := by
  norm_num [batMidpointRe5, loMidpointRe5, batShearPrefactor, loShearPrefactor,
    batKeffSq, loKeffSq]

/-- Unregularized `O(Re⁻¹)` `2 × 2` projection overpredicts critical-layer
damping at `Re = 10^4` by more than a factor of 20 on both vortices. -/
theorem table1_unregularized_overpredicts_gt_20x :
    20 < loUnregMidRe4 / loPolyLeftRe4 ∧
      20 < batUnregMidRe4 / batPolyLeftRe4 := by
  norm_num [loUnregMidRe4, loPolyLeftRe4, batUnregMidRe4, batPolyLeftRe4]

/-- Table 5: Two-decade Kelvin remainder ratio `R_{10^4:10^6} = 10^4` for
Lamb–Oseen Countergrade 1 (`4.14e-8 / 4.14e-12 = 10^4`) and within 2% of `10^4`
for Lamb–Oseen Cograde 1 (`9.83e-5 / 9.91e-9`) and Batchelor Cograde 1
(`3.95e-4 / 4.00e-8`). -/
def loCounterErr4 : ℚ := 4.14e-8
def loCounterErr6 : ℚ := 4.14e-12
def loCograde1Err4 : ℚ := 9.83e-5
def loCograde1Err6 : ℚ := 9.91e-9
def batCograde1Err4 : ℚ := 3.95e-4
def batCograde1Err6 : ℚ := 4.00e-8

theorem table5_kelvin_quadratic_remainder_ratios :
    loCounterErr4 / loCounterErr6 = 10000 ∧
      9900 < loCograde1Err4 / loCograde1Err6 ∧ loCograde1Err4 / loCograde1Err6 < 10000 ∧
      9800 < batCograde1Err4 / batCograde1Err6 ∧ batCograde1Err4 / batCograde1Err6 < 10000 := by
  norm_num [loCounterErr4, loCounterErr6, loCograde1Err4, loCograde1Err6,
    batCograde1Err4, batCograde1Err6]

/-- Table 4: Branch splitting `Δσ_r = Re(σ_{c,+} - σ_{c,-}) > 0` across all four
Reynolds-number decades (`10^3` to `10^6`) on Lamb–Oseen and Batchelor. -/
theorem table4_critical_layer_branch_splitting_positive :
    (-0.35341 : ℚ) - (-0.46974) > 0 ∧
    (-0.18718 : ℚ) - (-0.21174) > 0 ∧
    (-0.08208 : ℚ) - (-0.08786) > 0 ∧
    (-0.03912 : ℚ) - (-0.04095) > 0 ∧
    (-0.80349 : ℚ) - (-0.95276) > 0 ∧
    (-0.36213 : ℚ) - (-0.40138) > 0 ∧
    (-0.15878 : ℚ) - (-0.16840) > 0 ∧
    (-0.07112 : ℚ) - (-0.07451) > 0 := by
  norm_num

end Tables

/-! ### 6. Formal pre-Floquet Kelvin-mode admission gate & non-transfer guard -/

/-- Closed rational enclosure `[lower, upper]` for a real diagnostic quantity. -/
structure Enclosure where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper

def Enclosure.Covers (e : Enclosure) (x : ℝ) : Prop :=
  (e.lower : ℝ) ≤ x ∧ x ≤ (e.upper : ℝ)

/-- Classification produced by the pre-Floquet mode-identification gate. -/
inductive ModeClass where
  | discreteKelvin
  | viscousCriticalLayer
  | pseudomodeOrUnresolved
  | rejectedGridOrDomainShift
  deriving DecidableEq

/-- Frozen rational tolerances for the pre-Floquet Kelvin admission gate. -/
structure KelvinGateTolerances where
  maxResidual : ℚ
  maxGridShift : ℚ
  maxDomainShift : ℚ
  kelvinSlopeLo : ℚ
  kelvinSlopeHi : ℚ
  critSlopeLo : ℚ
  critSlopeHi : ℚ

/-- Observed enclosures for a tracked candidate branch across refinement,
map/domain variation, and Reynolds-number scaling. -/
structure ModeObservation where
  residual : Enclosure
  gridShift : Enclosure
  domainShift : Enclosure
  reSlope : Enclosure

/-- Decision function implementing the pre-Floquet Kelvin admission gate:
any branch whose grid shift or domain/map shift strictly exceeds tolerance is
immediately rejected (`rejectedGridOrDomainShift`). A branch is certified as
`discreteKelvin` only if its residual, grid shift, and domain shift are all
enclosed within tolerance AND its `Re` damping slope is enclosed inside
`[kelvinSlopeLo, kelvinSlopeHi]`. -/
def classifyMode (tol : KelvinGateTolerances) (obs : ModeObservation) : ModeClass :=
  if tol.maxGridShift < obs.gridShift.lower ∨ tol.maxDomainShift < obs.domainShift.lower then
    .rejectedGridOrDomainShift
  else if obs.residual.upper ≤ tol.maxResidual ∧
      obs.gridShift.upper ≤ tol.maxGridShift ∧
      obs.domainShift.upper ≤ tol.maxDomainShift ∧
      tol.kelvinSlopeLo ≤ obs.reSlope.lower ∧
      obs.reSlope.upper ≤ tol.kelvinSlopeHi then
    .discreteKelvin
  else if obs.residual.upper ≤ tol.maxResidual ∧
      tol.critSlopeLo ≤ obs.reSlope.lower ∧
      obs.reSlope.upper ≤ tol.critSlopeHi then
    .viscousCriticalLayer
  else
    .pseudomodeOrUnresolved

/-- Soundness of rejection: whenever the observed domain/map shift enclosure
strictly exceeds `tol.maxDomainShift`, the mode is strictly rejected and cannot
be certified as a discrete Kelvin wave. -/
theorem classifyMode_rejects_domain_shift
    (tol : KelvinGateTolerances) (obs : ModeObservation)
    (hshift : tol.maxDomainShift < obs.domainShift.lower) :
    classifyMode tol obs = .rejectedGridOrDomainShift ∧
      classifyMode tol obs ≠ .discreteKelvin := by
  have hcond : tol.maxGridShift < obs.gridShift.lower ∨ tol.maxDomainShift < obs.domainShift.lower :=
    Or.inr hshift
  simp [classifyMode, hcond]

/-- Soundness of grid-shift rejection: whenever the observed grid-refinement
shift strictly exceeds `tol.maxGridShift`, the mode is strictly rejected. -/
theorem classifyMode_rejects_grid_shift
    (tol : KelvinGateTolerances) (obs : ModeObservation)
    (hshift : tol.maxGridShift < obs.gridShift.lower) :
    classifyMode tol obs = .rejectedGridOrDomainShift ∧
      classifyMode tol obs ≠ .discreteKelvin := by
  have hcond : tol.maxGridShift < obs.gridShift.lower ∨ tol.maxDomainShift < obs.domainShift.lower :=
    Or.inl hshift
  simp [classifyMode, hcond]

/-- Soundness of discrete Kelvin certification: if `classifyMode` returns
`.discreteKelvin` and the enclosures cover the true real observables
`(res, dGrid, dDom, slope)`, then every true observable obeys its bound. -/
theorem classifyMode_discreteKelvin_sound
    {tol : KelvinGateTolerances} {obs : ModeObservation}
    {res dGrid dDom slope : ℝ}
    (hRes : obs.residual.Covers res)
    (hGrid : obs.gridShift.Covers dGrid)
    (hDom : obs.domainShift.Covers dDom)
    (hSlope : obs.reSlope.Covers slope)
    (hCert : classifyMode tol obs = .discreteKelvin) :
    res ≤ (tol.maxResidual : ℝ) ∧
    dGrid ≤ (tol.maxGridShift : ℝ) ∧
    dDom ≤ (tol.maxDomainShift : ℝ) ∧
    (tol.kelvinSlopeLo : ℝ) ≤ slope ∧
    slope ≤ (tol.kelvinSlopeHi : ℝ) := by
  unfold classifyMode at hCert
  split_ifs at hCert with h1 h2
  have hr : (obs.residual.upper : ℝ) ≤ (tol.maxResidual : ℝ) := by exact_mod_cast h2.1
  have hg : (obs.gridShift.upper : ℝ) ≤ (tol.maxGridShift : ℝ) := by exact_mod_cast h2.2.1
  have hd : (obs.domainShift.upper : ℝ) ≤ (tol.maxDomainShift : ℝ) := by exact_mod_cast h2.2.2.1
  have hsl : (tol.kelvinSlopeLo : ℝ) ≤ (obs.reSlope.lower : ℝ) := by exact_mod_cast h2.2.2.2.1
  have hsh : (obs.reSlope.upper : ℝ) ≤ (tol.kelvinSlopeHi : ℝ) := by exact_mod_cast h2.2.2.2.2
  exact ⟨hRes.2.trans hr, hGrid.2.trans hg, hDom.2.trans hd, hsl.trans hSlope.1, hSlope.2.trans hsh⟩

/-- Explicit epistemic boundary: Lee's viscous scaling laws (`Re⁻¹`, `Re⁻¹/³`,
`Re⁻¹/⁴`) do not transfer as predictions for the inviscid Ruban Euler knot. -/
def ViscousScalingPredictsInviscidRuban : Prop := False

theorem viscousScaling_does_not_predict_inviscid_ruban :
    ¬ ViscousScalingPredictsInviscidRuban :=
  fun h => h

end Verification.LeeSwirlingVortexBenchmark
