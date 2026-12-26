import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Conditional additive charge assignments on boundary winding (SST_T097). -/

namespace SST.Particles

/-- A fixed rational unit of charge gives a homomorphism on integer winding. -/
def boundaryCharge (unit : ℚ) : ℤ →+ ℚ where
  toFun w := (w : ℚ) * unit
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

theorem boundaryCharge_conjugation (unit : ℚ) (w : ℤ) :
    boundaryCharge unit (-w) = -boundaryCharge unit w := by
  simp [boundaryCharge]

theorem boundaryCharge_additive (unit : ℚ) (w v : ℤ) :
    boundaryCharge unit (w + v) = boundaryCharge unit w + boundaryCharge unit v :=
  map_add _ _ _

theorem leptonCharge_sectors :
    boundaryCharge 1 0 = 0 ∧ boundaryCharge 1 1 = 1 ∧ boundaryCharge 1 (-1) = -1 := by
  norm_num [boundaryCharge]

theorem fractionalCharge_image (q : ℚ) :
    (∃ w : ℤ, boundaryCharge (1 / 3) w = q) ↔ ∃ w : ℤ, q = (w : ℚ) / 3 := by
  simp only [boundaryCharge, AddMonoidHom.coe_mk]
  constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, ?_⟩ <;> simpa [div_eq_mul_inv] using hw.symm

/-- Topological labels alone carry no chosen boundary winding. -/
structure ChargeDescriptor where
  helicity : ℤ
  winding : ℤ

def descriptorCharge (unit : ℚ) (K : ChargeDescriptor) : ℚ := boundaryCharge unit K.winding

theorem helicity_does_not_determine_charge (h : ℤ) :
    ∃ K L : ChargeDescriptor, K.helicity = h ∧ L.helicity = h ∧
      descriptorCharge 1 K ≠ descriptorCharge 1 L := by
  refine ⟨⟨h, 0⟩, ⟨h, 1⟩, rfl, rfl, ?_⟩
  norm_num [descriptorCharge, boundaryCharge]

theorem lepton_normalization_does_not_determine_other_sector :
    ∃ f g : (ℤ × ℤ) →+ ℚ, f (1, 0) = g (1, 0) ∧ f (0, 1) ≠ g (0, 1) := by
  let f : (ℤ × ℤ) →+ ℚ := (boundaryCharge 1).comp (AddMonoidHom.fst ℤ ℤ)
  let g : (ℤ × ℤ) →+ ℚ := f + (boundaryCharge (1 / 3)).comp (AddMonoidHom.snd ℤ ℤ)
  refine ⟨f, g, ?_, ?_⟩ <;> norm_num [f, g, boundaryCharge]

end SST.Particles
