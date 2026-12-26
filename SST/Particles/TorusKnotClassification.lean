import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! Torus-knot polynomial invariants and the conditional spinorial ladder (SST_T096). -/

namespace SST.Particles

open Polynomial

/-- Positive coprime winding labels and the choice of mirror orientation. -/
structure TorusKnotType where
  p : ℕ
  q : ℕ
  p_pos : 0 < p
  q_pos : 0 < q
  coprime : p.Coprime q
  mirrored : Bool

def torusCrossingNumber (K : TorusKnotType) : ℕ :=
  min (K.p * (K.q - 1)) (K.q * (K.p - 1))

def torusBraidIndex (K : TorusKnotType) : ℕ := min K.p K.q

def torusSeifertGenus (K : TorusKnotType) : ℕ := (K.p - 1) * (K.q - 1) / 2

/-- The normalized integral Alexander polynomial for positive coprime windings.
The remaining divisors are precisely the factors not already in either winding. -/
noncomputable def torusAlexander (p q : ℕ) : ℤ[X] :=
  ∏ d ∈ (p*q).divisors \ (p.divisors ∪ q.divisors), cyclotomic d ℤ

theorem torusAlexander_mul (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hcop : p.Coprime q) :
    (X^p - 1) * (X^q - 1) * torusAlexander p q = ((X : ℤ[X])^(p*q) - 1) * (X - 1) := by
  let f (n : ℕ) := cyclotomic n ℤ
  have hn := (Nat.mul_pos hp hq).ne'
  have hsub : p.divisors ∪ q.divisors ⊆ (p*q).divisors :=
    Finset.union_subset
      (Nat.divisors_subset_of_dvd hn (dvd_mul_right p q))
      (Nat.divisors_subset_of_dvd hn (dvd_mul_left q p))
  have hi : p.divisors ∩ q.divisors = {1} := by
    ext d
    simp only [Finset.mem_inter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · intro hd
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd.1.1 hd.2.1)
    · rintro rfl
      exact ⟨⟨one_dvd _, hp.ne'⟩, ⟨one_dvd _, hq.ne'⟩⟩
  have hu := Finset.prod_union_inter (s₁ := p.divisors) (s₂ := q.divisors) (f := f)
  rw [hi, Finset.prod_singleton, show f 1 = X - 1 by exact cyclotomic_one ℤ] at hu
  rw [← prod_cyclotomic_eq_X_pow_sub_one hp ℤ, ← prod_cyclotomic_eq_X_pow_sub_one hq ℤ, ← hu]
  change ((∏ d ∈ p.divisors ∪ q.divisors, f d) * (X - 1)) *
    (∏ d ∈ (p*q).divisors \ (p.divisors ∪ q.divisors), f d) = _
  rw [mul_right_comm, mul_comm (∏ d ∈ p.divisors ∪ q.divisors, f d),
    Finset.prod_sdiff hsub, prod_cyclotomic_eq_X_pow_sub_one (Nat.mul_pos hp hq) ℤ]

theorem torusAlexander_swap (p q : ℕ) : torusAlexander p q = torusAlexander q p := by
  rw [torusAlexander, torusAlexander, Nat.mul_comm p q, Finset.union_comm]

theorem torusAlexander_degree (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    (torusAlexander p q).natDegree = (p - 1) * (q - 1) := by
  have hmono (n : ℕ) (hn : 0 < n) : ((X : ℤ[X])^n - 1).Monic := by
    simpa using monic_X_pow_sub_C (R := ℤ) (1 : ℤ) hn.ne'
  have hpq := hmono (p*q) (Nat.mul_pos hp hq)
  have hlin : ((X : ℤ[X]) - 1).Monic := by simpa using hmono 1 Nat.one_pos
  have hA : (torusAlexander p q).Monic :=
    monic_prod_of_monic _ _ fun n _ => cyclotomic.monic n ℤ
  have heq := congrArg natDegree (torusAlexander_mul p q hp hq hc)
  rw [((hmono p hp).mul (hmono q hq)).natDegree_mul hA,
    (hmono p hp).natDegree_mul (hmono q hq), hpq.natDegree_mul hlin] at heq
  simp only [← C_1, natDegree_X_pow_sub_C, natDegree_X_sub_C] at heq
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, one_mul, mul_one] at heq
  simp only [Nat.succ_eq_add_one]
  omega

theorem torusAlexander_degree_eq_twice_genus (K : TorusKnotType) :
    (torusAlexander K.p K.q).natDegree = 2 * torusSeifertGenus K := by
  rw [torusAlexander_degree K.p K.q K.p_pos K.q_pos K.coprime]
  have hmod : ((K.p - 1) * (K.q - 1)) % 2 = 0 := by
    by_cases h : K.p % 2 = 0
    · have hq : K.q % 2 ≠ 0 := by
        intro hz
        have hbad : 2 ∣ 1 := K.coprime.gcd_eq_one ▸
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero hz)
        norm_num at hbad
      have hq' : (K.q - 1) % 2 = 0 := by omega
      rw [Nat.mul_mod, hq', mul_zero, Nat.zero_mod]
    · have hp' : (K.p - 1) % 2 = 0 := by omega
      rw [Nat.mul_mod, hp', zero_mul, Nat.zero_mod]
  unfold torusSeifertGenus
  have hdiv := Nat.mod_add_div ((K.p - 1) * (K.q - 1)) 2
  omega

private theorem torusAlexander_unique (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (P : ℤ[X]) (hP : (X^p - 1) * (X^q - 1) * P = (X^(p*q) - 1) * (X - 1)) :
    torusAlexander p q = P := by
  have h (n : ℕ) (hn : 0 < n) : (X : ℤ[X])^n - 1 ≠ 0 := by
    simpa using (monic_X_pow_sub_C (R := ℤ) (1 : ℤ) hn.ne').ne_zero
  exact mul_left_cancel₀ (mul_ne_zero (h p hp) (h q hq)) ((torusAlexander_mul p q hp hq hc).trans hP.symm)

theorem torusAlexander_23 : torusAlexander 2 3 = X^2 - X + 1 := by
  apply torusAlexander_unique 2 3 (by decide) (by decide) (by decide)
  norm_num
  ring

theorem torusAlexander_25 : torusAlexander 2 5 = X^4 - X^3 + X^2 - X + 1 := by
  apply torusAlexander_unique 2 5 (by decide) (by decide) (by decide)
  norm_num
  ring

theorem torusAlexander_27 : torusAlexander 2 7 = X^6 - X^5 + X^4 - X^3 + X^2 - X + 1 := by
  apply torusAlexander_unique 2 7 (by decide) (by decide) (by decide)
  norm_num
  ring

theorem torusAlexander_34 : torusAlexander 3 4 = X^6 - X^5 + X^3 - X + 1 := by
  apply torusAlexander_unique 3 4 (by decide) (by decide) (by decide)
  norm_num
  ring

noncomputable def torusKnotDeterminant (p q : ℕ) : ℕ :=
  ((torusAlexander p q).eval (-1)).natAbs

theorem torusKnotDeterminant_examples :
    torusKnotDeterminant 2 3 = 3 ∧ torusKnotDeterminant 2 5 = 5 ∧
    torusKnotDeterminant 2 7 = 7 ∧ torusKnotDeterminant 3 4 = 3 := by
  norm_num [torusKnotDeterminant, torusAlexander_23, torusAlexander_25,
    torusAlexander_27, torusAlexander_34]

noncomputable def framingEnergy (base stiffness : ℝ) (χ : ℤ) : ℝ :=
  base + stiffness * (χ : ℝ)^2

theorem periodicFraming_ground {base stiffness : ℝ} (hk : 0 < stiffness) (χ : ℤ) :
    framingEnergy base stiffness 0 ≤ framingEnergy base stiffness χ ∧
    (framingEnergy base stiffness χ = framingEnergy base stiffness 0 ↔ χ = 0) := by
  simp only [framingEnergy, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hk.le (sq_nonneg _))
  · rw [add_eq_left, mul_eq_zero, or_iff_right hk.ne', pow_eq_zero_iff (by decide : 2 ≠ 0),
      Int.cast_eq_zero]

theorem antiperiodicFraming_ground {base stiffness : ℝ} (hk : 0 < stiffness) (χ : ℤ)
    (hodd : χ % 2 = 1) :
    framingEnergy base stiffness 1 ≤ framingEnergy base stiffness χ ∧
    (framingEnergy base stiffness χ = framingEnergy base stiffness 1 ↔ χ = 1 ∨ χ = -1) := by
  have hh : χ ≤ -1 ∨ 1 ≤ χ := by omega
  have hsq : 1 ≤ (χ : ℝ)^2 := by
    rcases hh with hl | hr
    · have h : (χ : ℝ) ≤ -1 := by exact_mod_cast hl
      nlinarith
    · have h : (1 : ℝ) ≤ χ := by exact_mod_cast hr
      nlinarith
  simp only [framingEnergy, Int.cast_one, one_pow]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hsq hk.le]
  · constructor
    · intro he
      have hzero : stiffness * ((χ : ℝ)^2 - 1) = 0 := by linarith
      have hh := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hk.ne')
      have ht : ((χ : ℝ)-1)*((χ : ℝ)+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp ht with h | h
      · exact Or.inl (by exact_mod_cast (sub_eq_zero.mp h))
      · exact Or.inr (by exact_mod_cast (show (χ : ℝ) = -1 by linarith))
    · rintro (rfl | rfl) <;> norm_num

def torusFramedSelfLinking (K : TorusKnotType) (χ : ℤ) : ℤ := (K.p : ℤ) * K.q + χ

theorem spinorialLadder {K : TorusKnotType} (hp : K.p = 2) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) :
    torusFramedSelfLinking K χ = 2 * K.q + 1 ∨
      torusFramedSelfLinking K χ = 2 * K.q - 1 := by
  rcases hχ with rfl | rfl
  · left; simp [torusFramedSelfLinking, hp]
  · right; simp [torusFramedSelfLinking, hp, sub_eq_add_neg]

end SST.Particles
