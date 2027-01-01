import Research.Penrose.TemperleyLieb
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Generic local Reidemeister algebra

Use the coefficient and its multiplicative inverse as independent arguments.
Only their product is set to one. The loop value does not need to be invertible.
-/

namespace SST.Penrose

section Algebra

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

def crossingValue (a b : R) (u : B) : B := a • (1 : B) + b • u

def bracketLoop (a b : R) : R := -(a ^ 2 + b ^ 2)

theorem reidemeisterII_pos_neg (a b : R) (hab : a * b = 1) (u : B)
    (hu : u * u = bracketLoop a b • u) :
    crossingValue a b u * crossingValue b a u = 1 := by
  have h : b * a = 1 := by rwa [mul_comm]
  have he : crossingValue a b u * crossingValue b a u =
      (a*b) • (1 : B) + (a^2+b^2+(b*a)*bracketLoop a b) • u := by
    simp only [crossingValue, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_smul, hu]
    module
  rw [he, hab, h]
  simp [bracketLoop]

theorem reidemeisterII_neg_pos (a b : R) (hab : a * b = 1) (u : B)
    (hu : u * u = bracketLoop a b • u) :
    crossingValue b a u * crossingValue a b u = 1 := by
  apply reidemeisterII_pos_neg b a (by rwa [mul_comm]) u
  simpa [bracketLoop, add_comm] using hu

private theorem tl_braid_expansion (δ a b : R) (t : TLAdjacent R B δ) :
    crossingValue a b t.u * crossingValue a b t.v * crossingValue a b t.u =
      (a^3) • (1 : B) + (a^2*b) • t.v + (2*a^2*b + a*b^2*δ + b^3) • t.u +
      (a*b^2) • (t.u*t.v) + (a*b^2) • (t.v*t.u) := by
  simp only [crossingValue, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_smul, t.sq_u, t.sandwich_u]
  module

theorem reidemeisterIII_braid (a b : R) (hab : a * b = 1)
    (t : TLAdjacent R B (bracketLoop a b)) :
    crossingValue a b t.u * crossingValue a b t.v * crossingValue a b t.u =
      crossingValue a b t.v * crossingValue a b t.u * crossingValue a b t.v := by
  let t' : TLAdjacent R B (bracketLoop a b) :=
    ⟨t.v, t.u, t.sq_v, t.sq_u, t.sandwich_v, t.sandwich_u⟩
  conv_rhs => change crossingValue a b t'.u * crossingValue a b t'.v * crossingValue a b t'.u
  rw [tl_braid_expansion, tl_braid_expansion]
  change _ = (a^3) • (1 : B) + (a^2*b) • t.u +
    (2*a^2*b + a*b^2*(bracketLoop a b) + b^3) • t.v +
    (a*b^2) • (t.v*t.u) + (a*b^2) • (t.u*t.v)
  have hc : 2*a^2*b + a*b^2*(bracketLoop a b) + b^3 = a^2*b := by
    calc
      _ = a^2*b + b*(a^2 + (a*b)*(bracketLoop a b) + b^2) := by ring
      _ = _ := by rw [hab]; simp [bracketLoop]
  rw [hc]
  module

/-- Positive RI has a circle in its first smoothing and a snake in its second. -/
theorem curl_pos_factor (a b : R) (hab : a * b = 1) : a * bracketLoop a b + b = -(a^3) := by
  calc
    _ = -(a^3) + b * (1 - a*b) := by unfold bracketLoop; ring
    _ = _ := by rw [hab, sub_self, mul_zero, add_zero]

theorem curl_neg_factor (a b : R) (hab : a * b = 1) : b * bracketLoop a b + a = -(b^3) := by
  have h := curl_pos_factor b a (by rwa [mul_comm])
  simpa [bracketLoop, add_comm] using h

theorem negativeOne_switch (u : B) :
    crossingValue (-1 : R) (-1) u = -(1 : B) - u := by
  simp [crossingValue, sub_eq_add_neg]

end Algebra

section Group

variable {G : Type*} [Group G]

theorem braid_mixed_left (x y : G) (h : x*y*x = y*x*y) :
    x*y*x⁻¹ = y⁻¹*x*y := by
  calc
    _ = y⁻¹*(y*x*y)*x⁻¹ := by group
    _ = y⁻¹*(x*y*x)*x⁻¹ := by rw [h]
    _ = _ := by group

theorem braid_mixed_right (x y : G) (h : x*y*x = y*x*y) :
    x⁻¹*y*x = y*x*y⁻¹ :=
  (braid_mixed_left y x h.symm).symm

theorem braid_inverse (x y : G) (h : x*y*x = y*x*y) :
    x⁻¹*y⁻¹*x⁻¹ = y⁻¹*x⁻¹*y⁻¹ := by
  simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv h

theorem braid_mixed_inverse_left (x y : G) (h : x*y*x = y*x*y) :
    x*y⁻¹*x⁻¹ = y⁻¹*x⁻¹*y := by
  simpa only [mul_inv_rev, mul_assoc, inv_inv] using congrArg Inv.inv (braid_mixed_left x y h)

theorem braid_mixed_inverse_right (x y : G) (h : x*y*x = y*x*y) :
    x⁻¹*y⁻¹*x = y*x⁻¹*y⁻¹ := by
  simpa only [mul_inv_rev, mul_assoc, inv_inv] using congrArg Inv.inv (braid_mixed_right x y h)

end Group

structure LocalBraidCrossing where
  right : Bool
  positive : Bool

inductive BraidHeightOrder
  | positive | negative | mixedLeft | mixedRight | inverseLeft | inverseRight

def BraidHeightOrder.signs : BraidHeightOrder → Bool × Bool × Bool
  | .positive => (true,true,true)
  | .negative => (false,false,false)
  | .mixedLeft => (true,true,false)
  | .mixedRight => (false,true,true)
  | .inverseLeft => (true,false,false)
  | .inverseRight => (false,false,true)

/-- Combinatorial certificates for cancellation and the six oriented height
orders of the local three-strand move. The words are data, independent of eval. -/
inductive LocalBraidMove
  | cancel (right positive : Bool)
  | reorder (height : BraidHeightOrder)

def LocalBraidMove.source : LocalBraidMove → List LocalBraidCrossing
  | .cancel right positive => [⟨right,positive⟩,⟨right,!positive⟩]
  | .reorder height =>
    let (a,b,c) := height.signs
    [⟨false,a⟩,⟨true,b⟩,⟨false,c⟩]

def LocalBraidMove.target : LocalBraidMove → List LocalBraidCrossing
  | .cancel _ _ => []
  | .reorder height =>
    let (a,b,c) := height.signs
    [⟨true,c⟩,⟨false,b⟩,⟨true,a⟩]

def evalLocalBraid {G : Type*} [Group G] (x y : G) (word : List LocalBraidCrossing) : G :=
  (word.map fun c =>
    let g := if c.right then y else x
    if c.positive then g else g⁻¹).prod

theorem localBraidMove_sound {G : Type*} [Group G] (x y : G) (h : x*y*x = y*x*y)
    (move : LocalBraidMove) : evalLocalBraid x y move.source = evalLocalBraid x y move.target := by
  cases move with
  | cancel r p => cases r <;> cases p <;> simp [evalLocalBraid, LocalBraidMove.source, LocalBraidMove.target]
  | reorder height =>
    cases height <;>
      simp [evalLocalBraid, LocalBraidMove.source, LocalBraidMove.target, BraidHeightOrder.signs,
        ← mul_assoc]
    · exact h
    · exact braid_inverse x y h
    · exact braid_mixed_left x y h
    · exact braid_mixed_right x y h
    · exact braid_mixed_inverse_left x y h
    · exact braid_mixed_inverse_right x y h

theorem localBraidMove_in_context {G : Type*} [Group G] (x y : G) (h : x*y*x = y*x*y)
    (move : LocalBraidMove) (before after : List LocalBraidCrossing) :
    evalLocalBraid x y (before ++ move.source ++ after) =
      evalLocalBraid x y (before ++ move.target ++ after) := by
  have hm := localBraidMove_sound x y h move
  simpa only [evalLocalBraid, List.map_append, List.prod_append] using
    congrArg (fun z => evalLocalBraid x y before * z * evalLocalBraid x y after) hm

def crossingUnit {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (a b : R) (hab : a*b = 1) (u : B) (hu : u*u = bracketLoop a b • u) : Bˣ :=
  ⟨crossingValue a b u, crossingValue b a u, reidemeisterII_pos_neg a b hab u hu,
    reidemeisterII_neg_pos a b hab u hu⟩

theorem crossingUnits_braid {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (a b : R) (hab : a*b = 1) (t : TLAdjacent R B (bracketLoop a b)) :
    crossingUnit a b hab t.u t.sq_u * crossingUnit a b hab t.v t.sq_v * crossingUnit a b hab t.u t.sq_u =
    crossingUnit a b hab t.v t.sq_v * crossingUnit a b hab t.u t.sq_u * crossingUnit a b hab t.v t.sq_v := by
  apply Units.ext
  exact reidemeisterIII_braid a b hab t

theorem specialized_crossing_eq_binor (i j k l : Fin 2) :
    -binorIdentity i j k l - binorCupCap i j k l = binorCross i j k l := by
  linarith [binor_four_port_relation i j k l]

end SST.Penrose
