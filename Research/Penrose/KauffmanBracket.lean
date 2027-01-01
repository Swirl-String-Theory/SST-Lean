import Research.Penrose.Reidemeister
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring

/-! # Laurent state sums and two-strand closure -/

namespace SST.Penrose

open LaurentPolynomial

abbrev BracketLaurent := LaurentPolynomial ℤ

noncomputable section

def bracketA : BracketLaurent := T 1

def bracketAInv : BracketLaurent := T (-1)

theorem bracketA_mul_inv : bracketA * bracketAInv = 1 := by
  rw [bracketA, bracketAInv, ← T_add]
  exact T_zero

def laurentLoop : BracketLaurent := bracketLoop bracketA bracketAInv

def evaluateNegOne : BracketLaurent →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

@[simp] theorem evaluateNegOne_A : evaluateNegOne bracketA = -1 := by
  simp [evaluateNegOne, bracketA, eval₂_T]

@[simp] theorem evaluateNegOne_AInv : evaluateNegOne bracketAInv = -1 := by
  simp [evaluateNegOne, bracketAInv, eval₂_T]

@[simp] theorem evaluateNegOne_loop : evaluateNegOne laurentLoop = -2 := by
  norm_num [laurentLoop, bracketLoop]

/-- A smoothing of a nonempty link always has at least one circle. -/
structure NonemptySmoothing where
  exponent : ℤ
  extraCircles : ℕ

def usualBracket (states : List NonemptySmoothing) : BracketLaurent :=
  (states.map fun s => T s.exponent * laurentLoop ^ s.extraCircles).sum

def multiplicativeBracket (states : List NonemptySmoothing) : BracketLaurent :=
  (states.map fun s => T s.exponent * laurentLoop ^ (s.extraCircles+1)).sum

theorem multiplicative_eq_delta_mul_usual (states : List NonemptySmoothing) :
    multiplicativeBracket states = laurentLoop * usualBracket states := by
  induction states with
  | nil => simp [multiplicativeBracket, usualBracket]
  | cons s rest ih =>
    change T s.exponent * laurentLoop^(s.extraCircles+1) + multiplicativeBracket rest =
      laurentLoop * (T s.exponent * laurentLoop^s.extraCircles + usualBracket rest)
    rw [ih, pow_succ]
    ring

theorem bracket_specialization_respects_product (p q : BracketLaurent) :
    evaluateNegOne (p * q) = evaluateNegOne p * evaluateNegOne q := map_mul _ _ _

/-- The positive curl is the unit `-A^3`. -/
def curlUnit : BracketLaurentˣ :=
  ⟨-T 3, -T (-3), by rw [neg_mul_neg, ← T_add]; exact T_zero,
    by rw [neg_mul_neg, ← T_add]; exact T_zero⟩

def writheNormalize (p : BracketLaurent) (w : ℤ) : BracketLaurent :=
  ((curlUnit ^ (-w)).val) * p

theorem writheNormalize_curl_pos (p : BracketLaurent) (w : ℤ) :
    writheNormalize (curlUnit.val * p) (w+1) = writheNormalize p w := by
  unfold writheNormalize
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add_one, show -(w+1)+1 = -w by omega]

theorem writheNormalize_curl_neg (p : BracketLaurent) (w : ℤ) :
    writheNormalize (curlUnit.inv * p) (w-1) = writheNormalize p w := by
  unfold writheNormalize
  change ((curlUnit ^ (-(w-1))).val) * ((curlUnit⁻¹).val * p) = _
  rw [← mul_assoc, ← Units.val_mul, ← zpow_sub_one, show -(w-1)-1 = -w by omega]

/-- Multiply by a crossing in the `I,U` basis, with `U² = δ U`. -/
def twoStrandCoefficients {R : Type*} [CommRing R] (a b : R) : ℕ → R × R
  | 0 => (1, 0)
  | n+1 => let (u,v) := twoStrandCoefficients a b n
           (u*a, u*b + v*a + bracketLoop a b*v*b)

def twoStrandUsual {R : Type*} [CommRing R] (a b : R) (n : ℕ) : R :=
  let (u,v) := twoStrandCoefficients a b n
  u * bracketLoop a b + v

def twoStrandNormalized (k : ℤ) : BracketLaurent :=
  let p := if k < 0 then twoStrandUsual bracketAInv bracketA k.natAbs
    else twoStrandUsual bracketA bracketAInv k.natAbs
  writheNormalize p k

theorem map_twoStrandUsual {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : R) (n : ℕ) :
    f (twoStrandUsual a b n) = twoStrandUsual (f a) (f b) n := by
  have h (k : ℕ) : Prod.map f f (twoStrandCoefficients a b k) =
      twoStrandCoefficients (f a) (f b) k := by
    induction k with
    | zero => simp [twoStrandCoefficients]
    | succ k ih =>
      rcases h₁ : twoStrandCoefficients a b k with ⟨u,v⟩
      have h₂ : twoStrandCoefficients (f a) (f b) k = (f u, f v) := by
        simpa [h₁] using ih.symm
      simp [twoStrandCoefficients, h₁, h₂, bracketLoop]
  rcases h₁ : twoStrandCoefficients a b n with ⟨u,v⟩
  have h₂ : twoStrandCoefficients (f a) (f b) n = (f u, f v) := by
    simpa [h₁] using (h n).symm
  simp [twoStrandUsual, h₁, h₂, bracketLoop]

theorem map_writheNormalize {R : Type*} [CommRing R] (f : BracketLaurent →+* R)
    (p : BracketLaurent) (w : ℤ) :
    f (writheNormalize p w) = ((Units.map f.toMonoidHom curlUnit)^(-w)).val * f p := by
  rw [writheNormalize, map_mul]
  change ((Units.map f.toMonoidHom (curlUnit^(-w))).val) * f p = _
  rw [map_zpow]

theorem evaluateNegOne_normalized (k : ℤ) :
    evaluateNegOne (twoStrandNormalized k) = twoStrandUsual (-1 : ℤ) (-1) k.natAbs := by
  have hu : Units.map evaluateNegOne.toMonoidHom curlUnit = 1 := by
    apply Units.ext
    norm_num [curlUnit, evaluateNegOne, eval₂_T]
  unfold twoStrandNormalized
  rw [map_writheNormalize, hu, one_zpow, Units.val_one, one_mul]
  split <;> simp [map_twoStrandUsual]

end

end SST.Penrose
