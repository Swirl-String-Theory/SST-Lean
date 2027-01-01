import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! # SI null stress with the magnetic argument expressed in electric units -/

open scoped Matrix

namespace SST.Penrose.NullElectromagneticStress

noncomputable section

/-- `b` is `c B`, so both vector arguments have the units of `E`. -/
def meanFieldSquare (e b : Fin 3 → ℝ) : ℝ := ((e ⬝ᵥ e) + (b ⬝ᵥ b))/2

def emDensity (ε : ℝ) (e b : Fin 3 → ℝ) : ℝ := ε * meanFieldSquare e b

def poyntingOverC (ε : ℝ) (e b : Fin 3 → ℝ) : Fin 3 → ℝ := ε • (e ⨯₃ b)

def energyDirection (e b : Fin 3 → ℝ) : Fin 3 → ℝ := (meanFieldSquare e b)⁻¹ • (e ⨯₃ b)

theorem poyntingCeiling_gapIdentity (ε : ℝ) (e b : Fin 3 → ℝ) :
    emDensity ε e b ^ 2 - (poyntingOverC ε e b ⬝ᵥ poyntingOverC ε e b) =
      ε^2/4 * (((e ⬝ᵥ e) - (b ⬝ᵥ b))^2 + 4*(e ⬝ᵥ b)^2) := by
  rw [emDensity,meanFieldSquare,poyntingOverC,smul_dotProduct,dotProduct_smul,cross_dot_cross,
    dotProduct_comm b e]
  ring

theorem nullPoynting_unit (e b : Fin 3 → ℝ) (heq : b ⬝ᵥ b = e ⬝ᵥ e)
    (horth : e ⬝ᵥ b = 0) (hn : 0 < e ⬝ᵥ e) :
    energyDirection e b ⬝ᵥ energyDirection e b = 1 := by
  have hmean : meanFieldSquare e b = e ⬝ᵥ e := by rw [meanFieldSquare,heq]; ring
  rw [energyDirection,smul_dotProduct,dotProduct_smul,cross_dot_cross,dotProduct_comm b e,
    heq,horth,hmean]
  simp only [smul_eq_mul]
  field_simp [hn.ne']
  ring

theorem poynting_is_density_times_direction (ε : ℝ) (e b : Fin 3 → ℝ)
    (h : 0 < meanFieldSquare e b) : poyntingOverC ε e b = emDensity ε e b • energyDirection e b := by
  rw [poyntingOverC,emDensity,energyDirection,smul_smul,mul_assoc,mul_inv_cancel₀ h.ne',mul_one]

private theorem cross_outer_entry (e b : Fin 3 → ℝ) (i j : Fin 3) :
    (e ⨯₃ b) i * (e ⨯₃ b) j =
      (if i = j then (e ⬝ᵥ e) * (b ⬝ᵥ b) - (e ⬝ᵥ b)^2 else 0) -
        (b ⬝ᵥ b) * e i * e j - (e ⬝ᵥ e) * b i * b j +
        (e ⬝ᵥ b) * (e i * b j + b i * e j) := by
  fin_cases i <;> fin_cases j <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- This is `-σ` in the T089 Maxwell stress convention. -/
def spatialEnergyMomentum (ε : ℝ) (e b : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then emDensity ε e b else 0) - ε * (e i * e j + b i * b j)

theorem nullStress_rankOne (ε : ℝ) (e b : Fin 3 → ℝ) (i j : Fin 3)
    (heq : b ⬝ᵥ b = e ⬝ᵥ e) (horth : e ⬝ᵥ b = 0) (hn : 0 < e ⬝ᵥ e) :
    spatialEnergyMomentum ε e b i j = emDensity ε e b * energyDirection e b i * energyDirection e b j := by
  have hmean : meanFieldSquare e b = e ⬝ᵥ e := by rw [meanFieldSquare,heq]; ring
  have hCross := cross_outer_entry e b i j
  rw [heq,horth,zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero,zero_mul,add_zero] at hCross
  unfold spatialEnergyMomentum emDensity energyDirection
  simp only [hmean,Pi.smul_apply,smul_eq_mul]
  by_cases hij : i = j
  · rw [ite_eq_left hij] at hCross ⊢
    field_simp [hn.ne']
    linear_combination -ε * hCross
  · rw [ite_eq_right hij] at hCross ⊢
    field_simp [hn.ne']
    linear_combination -ε * hCross

/-- The `none` index is the temporal direction in coordinates `x⁰ = c t`. -/
def energyMomentumTensor (ε : ℝ) (e b : Fin 3 → ℝ) : Option (Fin 3) → Option (Fin 3) → ℝ
  | none, none => emDensity ε e b
  | none, some j => poyntingOverC ε e b j
  | some i, none => poyntingOverC ε e b i
  | some i, some j => spatialEnergyMomentum ε e b i j

def propagationVector (e b : Fin 3 → ℝ) : Option (Fin 3) → ℝ
  | none => 1
  | some i => energyDirection e b i

theorem nullEnergyMomentum_tensor (ε : ℝ) (e b : Fin 3 → ℝ) (i j : Option (Fin 3))
    (heq : b ⬝ᵥ b = e ⬝ᵥ e) (horth : e ⬝ᵥ b = 0) (hn : 0 < e ⬝ᵥ e) :
    energyMomentumTensor ε e b i j = emDensity ε e b * propagationVector e b i * propagationVector e b j := by
  have hmean : 0 < meanFieldSquare e b := by rw [meanFieldSquare,heq]; linarith
  have flux (k : Fin 3) := congrFun (poynting_is_density_times_direction ε e b hmean) k
  cases i <;> cases j <;>
    simp [energyMomentumTensor,propagationVector,flux,Pi.smul_apply,smul_eq_mul,
      nullStress_rankOne ε e b _ _ heq horth hn]

def riemannSilberstein (e b : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun i => (e i : ℂ) + Complex.I * (b i : ℂ)

theorem rs_cross_conjugate (e b : Fin 3 → ℝ) (i : Fin 3) :
    (riemannSilberstein e b ⨯₃ (fun j => star (riemannSilberstein e b j))) i =
      -2 * Complex.I * ((e ⨯₃ b) i : ℂ) := by
  apply Complex.ext <;> fin_cases i <;>
    simp [riemannSilberstein,cross_apply,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] <;> ring

theorem rs_dot_conjugate (e b : Fin 3 → ℝ) :
    riemannSilberstein e b ⬝ᵥ (fun j => star (riemannSilberstein e b j)) =
      (((e ⬝ᵥ e) + (b ⬝ᵥ b) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [dotProduct,Fin.sum_univ_three,riemannSilberstein,Complex.mul_re,Complex.mul_im] <;> ring

theorem rsVelocity_correctFactor (e b : Fin 3 → ℝ) (i : Fin 3) (hu : 0 < meanFieldSquare e b) :
    let F := riemannSilberstein e b
    Complex.I * (F ⨯₃ (fun j => star (F j))) i / (F ⬝ᵥ (fun j => star (F j))) =
      ((energyDirection e b i : ℝ) : ℂ) := by
  have hpos : 0 < (e ⬝ᵥ e) + (b ⬝ᵥ b) := by unfold meanFieldSquare at hu; linarith
  have hden := Complex.ofReal_ne_zero.mpr hpos.ne'
  dsimp only
  rw [rs_cross_conjugate,rs_dot_conjugate]
  have hnum : Complex.I * (-2 * Complex.I * ((e ⨯₃ b) i : ℂ)) = 2 * ((e ⨯₃ b) i : ℂ) := by
    linear_combination (-2 * ((e ⨯₃ b) i : ℂ)) * Complex.I_mul_I
  rw [hnum]
  change _ = (((meanFieldSquare e b)⁻¹ * (e ⨯₃ b) i : ℝ) : ℂ)
  simp only [meanFieldSquare,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp [hden]

end
end SST.Penrose.NullElectromagneticStress
