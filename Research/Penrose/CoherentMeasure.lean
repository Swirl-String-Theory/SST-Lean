import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Exact coherent-state latitude integrals -/

namespace SST.Penrose

open scoped Nat

theorem coherent_beta (a b : ℕ) :
    Complex.betaIntegral ((a : ℂ)+1) ((b : ℂ)+1) =
      ((a ! : ℕ) : ℂ) * (b ! : ℂ) / ((a+b+1)! : ℂ) := by
  have ha : 0 < (((a : ℂ)+1)).re := by simp; positivity
  have hb : 0 < (((b : ℂ)+1)).re := by simp; positivity
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (a : ℂ)+1+((b : ℂ)+1) = ((a+b+1 : ℕ) : ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at h
  have hn : (((a+b+1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a+b+1)
  apply (eq_div_iff hn).2
  rw [mul_comm, ← h]

def betaWeight (a b : ℕ) : ℚ := (a ! : ℚ) * (b ! : ℚ) / ((a+b+1)! : ℚ)

theorem coherent_latitude_mass (a b : ℕ) :
    ((a+b+1 : ℕ) : ℚ) * ((a+b).choose a : ℚ) * betaWeight a b = 1 := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have h' : ((a+b).choose a : ℚ) * (a ! : ℚ) * (b ! : ℚ) = ((a+b)! : ℚ) := by
    rw [show (a+b)-a=b by omega] at h
    exact_mod_cast h
  have hn : ((a+b)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a+b)
  have hm : (a : ℚ)+b+1 ≠ 0 := by positivity
  unfold betaWeight
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hn, hm]
  nlinarith only [congrArg (fun t : ℚ => ((a : ℚ)+b+1)*t) h']

theorem coherent_latitude_first (a b : ℕ) :
    betaWeight (a+1) b / betaWeight a b = ((a : ℚ)+1)/(a+b+2) := by
  have ha : (a ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (b ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  have hd : ((a+b+1)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a+b+1)
  have hn : (a : ℚ)+b+2 ≠ 0 := by positivity
  unfold betaWeight
  rw [Nat.factorial_succ a, show a+1+b+1 = (a+b+1)+1 by omega, Nat.factorial_succ (a+b+1)]
  push_cast
  field_simp [ha, hb, hd, hn]
  ring

theorem coherent_latitude_second (a b : ℕ) :
    betaWeight (a+2) b / betaWeight a b =
      (((a : ℚ)+1)*(a+2))/((a+b+2)*(a+b+3)) := by
  have hm : betaWeight (a+1) b ≠ 0 := by
    unfold betaWeight
    positivity
  calc
    _ = (betaWeight (a+2) b / betaWeight (a+1) b) *
        (betaWeight (a+1) b / betaWeight a b) := by field_simp
    _ = _ := by
      rw [show a+2=a+1+1 by omega, coherent_latitude_first, coherent_latitude_first]
      push_cast
      have h₂ : (a : ℚ)+b+2 ≠ 0 := by positivity
      have h₃ : (a : ℚ)+b+3 ≠ 0 := by positivity
      field_simp [h₂, h₃]
      ring

end SST.Penrose
