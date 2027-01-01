import Research.Penrose.Recoupling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Local contraction and resolution of compact tensor fabrics -/

open scoped BigOperators

namespace SST.Penrose

theorem tensor_contract_local {S T : Type*} [Fintype S] [Fintype T]
    {R : Type*} [CommSemiring R] (left right : S → T → R) (environment : S → R) :
    (∑ p : S × T, environment p.1 * (left p.1 p.2 * right p.1 p.2)) =
      ∑ u, environment u * (∑ v, left u v * right u v) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]

theorem tensor_contract_disjoint {S T : Type*} [Fintype S] [Fintype T]
    {R : Type*} [CommSemiring R] (left : S → R) (right : T → R) :
    (∑ p : S × T, left p.1*right p.2) = (∑ u,left u)*(∑ v,right v) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem wire_resolution_sound {ι σ κ γ R : Type*} [Fintype σ] [Fintype γ]
    [DecidableEq σ] [Semiring R] (left : Matrix ι σ R) (right : Matrix σ κ R)
    (projector : γ → Matrix σ σ R) (h : ∑ i, projector i = 1) :
    ∑ i, (left*projector i)*right = left*right := by
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, h, Matrix.mul_one]

theorem compact_reduction_descends (v e v' e' : ℕ)
    (h : v' ≤ v) (he : e' < e) : v'+e' < v+e := by omega

theorem trivalentWard_at_intertwiner {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [Ring R] (incomingLeft incomingRight : Matrix ι ι R) (outgoing : Matrix κ κ R)
    (vertex : Matrix κ ι R) (h : outgoing*vertex = vertex*(incomingLeft+incomingRight)) :
    outgoing*vertex - vertex*incomingLeft - vertex*incomingRight = 0 := by
  rw [h, Matrix.mul_add, add_sub_cancel_left, sub_self]

end SST.Penrose
