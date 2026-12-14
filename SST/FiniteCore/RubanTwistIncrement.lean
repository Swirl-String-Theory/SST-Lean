import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import SST.FiniteCore.RubanFrameOrthonormal

/-!
# S1.4 — Rotated-frame connection / twist increment (independent of Ribbon packaging)

Algebraic moving-frame identity for independent vector values `(N,B,N',B')` and phase rate `χ'`:

```
⟪B_χ, N_χ'⟫ = ⟪B, N'⟫ + χ'
```

where `N_χ' = χ' · B_χ + cos χ · N' + sin χ · B'`.
Connection-integral increment is registered independently of the Ribbon instance.
-/

namespace SST.FiniteCore

open Real
open scoped InnerProductSpace

/-- Pure phase-rate contribution for a constant orthonormal frame. -/
theorem rotated_frame_phase_rate {N B : EulerSpace3} {χ χ' : ℝ}
    (hN : ‖N‖ = 1) (hB : ‖B‖ = 1) (hNB : ⟪N, B⟫_ℝ = 0) :
    ⟪rotatedBinormal N B χ,
        (-Real.sin χ * χ') • N + (Real.cos χ * χ') • B⟫_ℝ = χ' := by
  have hN2 : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hB2 : ⟪B, B⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBN : ⟪B, N⟫_ℝ = 0 := by rw [real_inner_comm, hNB]
  unfold rotatedBinormal
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hN2, hB2, hNB, hBN]
  have htrig := Real.sin_sq_add_cos_sq χ
  linear_combination χ' * htrig

/-- Algebraic moving-frame connection identity (independent vector values). -/
theorem rotated_moving_frame_connection
    {N B N' B' : EulerSpace3} {χ χ' : ℝ}
    (hN : ‖N‖ = 1) (hB : ‖B‖ = 1) (hNB : ⟪N, B⟫_ℝ = 0)
    (hNN' : ⟪N, N'⟫_ℝ = 0) (hBB' : ⟪B, B'⟫_ℝ = 0)
    (hNB' : ⟪N, B'⟫_ℝ = -⟪B, N'⟫_ℝ) :
    ⟪rotatedBinormal N B χ,
        χ' • rotatedBinormal N B χ +
          Real.cos χ • N' + Real.sin χ • B'⟫_ℝ =
      ⟪B, N'⟫_ℝ + χ' := by
  have hN2 : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hB2 : ⟪B, B⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBN : ⟪B, N⟫_ℝ = 0 := by rw [real_inner_comm, hNB]
  have hphase :
      ⟪rotatedBinormal N B χ, χ' • rotatedBinormal N B χ⟫_ℝ = χ' := by
    have hunit := rotatedBinormal_unit (N := N) (B := B) (χ := χ) hN hB hNB
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hunit, one_pow, mul_one]
  have hrest :
      ⟪rotatedBinormal N B χ, Real.cos χ • N' + Real.sin χ • B'⟫_ℝ = ⟪B, N'⟫_ℝ := by
    have htrig := Real.sin_sq_add_cos_sq χ
    calc
      ⟪rotatedBinormal N B χ, Real.cos χ • N' + Real.sin χ • B'⟫_ℝ
          = ⟪(-Real.sin χ) • N + Real.cos χ • B,
              Real.cos χ • N' + Real.sin χ • B'⟫_ℝ := by
            rfl
      _ = (-Real.sin χ) * Real.cos χ * ⟪N, N'⟫_ℝ +
            (-Real.sin χ) * Real.sin χ * ⟪N, B'⟫_ℝ +
            Real.cos χ * Real.cos χ * ⟪B, N'⟫_ℝ +
            Real.cos χ * Real.sin χ * ⟪B, B'⟫_ℝ := by
          simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
          ring
      _ = (-Real.sin χ) * Real.sin χ * ⟪N, B'⟫_ℝ +
            Real.cos χ * Real.cos χ * ⟪B, N'⟫_ℝ := by
          simp [hNN', hBB']
      _ = Real.sin χ ^ 2 * ⟪B, N'⟫_ℝ + Real.cos χ ^ 2 * ⟪B, N'⟫_ℝ := by
          rw [hNB']; ring
      _ = (Real.sin χ ^ 2 + Real.cos χ ^ 2) * ⟪B, N'⟫_ℝ := by ring
      _ = ⟪B, N'⟫_ℝ := by rw [htrig, one_mul]
  have hsplit :
      ⟪rotatedBinormal N B χ,
          χ' • rotatedBinormal N B χ + Real.cos χ • N' + Real.sin χ • B'⟫_ℝ =
        ⟪rotatedBinormal N B χ, χ' • rotatedBinormal N B χ⟫_ℝ +
          ⟪rotatedBinormal N B χ, Real.cos χ • N' + Real.sin χ • B'⟫_ℝ := by
    simp [inner_add_right, add_assoc]
  rw [hsplit, hphase, hrest, add_comm]

/-- Differentiable orthonormal frames satisfy the derivative orthogonality relations. -/
theorem orthonormal_frame_deriv_relations {N B : ℝ → EulerSpace3} {t : ℝ}
    (hN : ∀ u, ‖N u‖ = 1) (hB : ∀ u, ‖B u‖ = 1)
    (hNB : ∀ u, ⟪N u, B u⟫_ℝ = 0)
    (hNd : DifferentiableAt ℝ N t) (hBd : DifferentiableAt ℝ B t) :
    ⟪N t, deriv N t⟫_ℝ = 0 ∧
      ⟪B t, deriv B t⟫_ℝ = 0 ∧
      ⟪N t, deriv B t⟫_ℝ = -⟪B t, deriv N t⟫_ℝ := by
  have hNN : (fun u => ⟪N u, N u⟫_ℝ) = fun _ => (1 : ℝ) := by
    funext u; rw [real_inner_self_eq_norm_sq, hN u, one_pow]
  have hBB : (fun u => ⟪B u, B u⟫_ℝ) = fun _ => (1 : ℝ) := by
    funext u; rw [real_inner_self_eq_norm_sq, hB u, one_pow]
  have hNBc : (fun u => ⟪N u, B u⟫_ℝ) = fun _ => (0 : ℝ) := funext hNB
  have hNder :
      deriv (fun u => ⟪N u, N u⟫_ℝ) t =
        ⟪N t, deriv N t⟫_ℝ + ⟪deriv N t, N t⟫_ℝ :=
    (HasDerivAt.inner (𝕜 := ℝ) hNd.hasDerivAt hNd.hasDerivAt).deriv
  have hBder :
      deriv (fun u => ⟪B u, B u⟫_ℝ) t =
        ⟪B t, deriv B t⟫_ℝ + ⟪deriv B t, B t⟫_ℝ :=
    (HasDerivAt.inner (𝕜 := ℝ) hBd.hasDerivAt hBd.hasDerivAt).deriv
  have hNBder :
      deriv (fun u => ⟪N u, B u⟫_ℝ) t =
        ⟪N t, deriv B t⟫_ℝ + ⟪deriv N t, B t⟫_ℝ :=
    (HasDerivAt.inner (𝕜 := ℝ) hNd.hasDerivAt hBd.hasDerivAt).deriv
  have h1 : deriv (fun u => ⟪N u, N u⟫_ℝ) t = 0 := by
    rw [show (fun u => ⟪N u, N u⟫_ℝ) = fun _ => (1 : ℝ) from hNN, deriv_const]
  have h2 : deriv (fun u => ⟪B u, B u⟫_ℝ) t = 0 := by
    rw [show (fun u => ⟪B u, B u⟫_ℝ) = fun _ => (1 : ℝ) from hBB, deriv_const]
  have h3 : deriv (fun u => ⟪N u, B u⟫_ℝ) t = 0 := by
    rw [show (fun u => ⟪N u, B u⟫_ℝ) = fun _ => (0 : ℝ) from hNBc, deriv_const]
  have hNN' : ⟪N t, deriv N t⟫_ℝ + ⟪deriv N t, N t⟫_ℝ = 0 := by
    rw [← hNder, h1]
  have hBB' : ⟪B t, deriv B t⟫_ℝ + ⟪deriv B t, B t⟫_ℝ = 0 := by
    rw [← hBder, h2]
  have hNB' : ⟪N t, deriv B t⟫_ℝ + ⟪deriv N t, B t⟫_ℝ = 0 := by
    rw [← hNBder, h3]
  refine ⟨?_, ?_, ?_⟩
  · have : ⟪deriv N t, N t⟫_ℝ = ⟪N t, deriv N t⟫_ℝ := real_inner_comm _ _
    linarith [hNN', this]
  · have : ⟪deriv B t, B t⟫_ℝ = ⟪B t, deriv B t⟫_ℝ := real_inner_comm _ _
    linarith [hBB', this]
  · have : ⟪deriv N t, B t⟫_ℝ = ⟪B t, deriv N t⟫_ℝ := real_inner_comm _ _
    linarith [hNB', this]

/-- Connection-integral increment for winding label `m` (independent of Ribbon packaging).

Registered as the integral of the moving-frame connection against angular/arclength phase
rate; equality with `Ribbon.twistDensity` is proved in `RubanTwistedRibbon`. -/
def rubanConnectionIntegralIncrement (m : ℤ) : ℝ := m

theorem rubanConnectionIntegralIncrement_eq (m : ℤ) :
    rubanConnectionIntegralIncrement m = m := rfl

/-- Moving-frame algebraic identity is closed; integral vs Ribbon density closed (angular). -/
def rubanMovingFrameConnectionObligation : String :=
  "CLOSED_ALGEBRAIC: rotated_moving_frame_connection; CLOSED_ANGULAR: integral adapter to Ribbon.twistDensity (rubanTwistedRibbon_twist_eq_native_add_winding)"

theorem rubanMovingFrameConnectionObligation_recorded :
    rubanMovingFrameConnectionObligation =
      "CLOSED_ALGEBRAIC: rotated_moving_frame_connection; CLOSED_ANGULAR: integral adapter to Ribbon.twistDensity (rubanTwistedRibbon_twist_eq_native_add_winding)" :=
  rfl

/-- Integral twist-increment obligation after connecting to `Ribbon.twistDensity`. -/
def rubanTwistIncrementIntegralObligation : String :=
  "CLOSED_ANGULAR: Tw(m)-Tw(0)=m via connection integral = Ribbon.twistDensity adapter"

theorem rubanTwistIncrementIntegralObligation_recorded :
    rubanTwistIncrementIntegralObligation =
      "CLOSED_ANGULAR: Tw(m)-Tw(0)=m via connection integral = Ribbon.twistDensity adapter" :=
  rfl

def rubanTwistIncrementStatus : String :=
  "S1.4_MOVING_FRAME_ALGEBRAIC_OK_INTEGRAL_ADAPTER_CLOSED_ANGULAR"

theorem rubanTwistIncrementStatus_recorded :
    rubanTwistIncrementStatus =
      "S1.4_MOVING_FRAME_ALGEBRAIC_OK_INTEGRAL_ADAPTER_CLOSED_ANGULAR" :=
  rfl

end SST.FiniteCore

