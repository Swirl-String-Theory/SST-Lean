import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Trivalent doubled-spin labels

Penrose's trivalent admissibility rule on the natural labels `n = 2j`.
The coupling dimension identity here is a finite arithmetic statement.
-/

open scoped BigOperators

namespace SST.Penrose

/-- The three triangle inequalities and the even total label at a trivalent vertex. -/
def Admissible (a b c : ℕ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ (a + b + c) % 2 = 0

instance (a b c : ℕ) : Decidable (Admissible a b c) := by
  unfold Admissible
  infer_instance

/-- The dimension associated with a doubled-spin label. -/
def spinDim (n : ℕ) : ℕ := n + 1

theorem admissible_swap (a b c : ℕ) :
    Admissible a b c ↔ Admissible b a c := by
  unfold Admissible
  omega

theorem admissible_rotate (a b c : ℕ) :
    Admissible a b c ↔ Admissible b c a := by
  unfold Admissible
  omega

@[simp] theorem admissible_zero_left (b c : ℕ) : Admissible 0 b c ↔ c = b := by
  unfold Admissible
  omega

/-- The counts `x`, `y`, `z` join the leg pairs `ab`, `bc`, `ca`, respectively. -/
theorem admissible_iff_strand_counts (a b c : ℕ) :
    Admissible a b c ↔ ∃ x y z : ℕ, a = x + z ∧ b = x + y ∧ c = y + z := by
  constructor
  · intro h
    unfold Admissible at h
    refine ⟨(a + b - c) / 2, (b + c - a) / 2, (c + a - b) / 2, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨x, y, z, ha, hb, hc⟩
    unfold Admissible
    omega

theorem strand_counts_unique {a b c : ℕ} {x y z x' y' z' : ℕ}
    (ha : a = x + z) (hb : b = x + y) (hc : c = y + z)
    (ha' : a = x' + z') (hb' : b = x' + y') (hc' : c = y' + z') :
    x = x' ∧ y = y' ∧ z = z' := by
  omega

/-- The finite set of labels compatible with both input legs. -/
def admissibleOutputs (a b : ℕ) : Finset ℕ :=
  (Finset.range (a + b + 1)).filter (Admissible a b)

@[simp] theorem mem_admissibleOutputs {a b c : ℕ} :
    c ∈ admissibleOutputs a b ↔ Admissible a b c := by
  simp only [admissibleOutputs, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le h.2.2.1, h⟩⟩

theorem admissibleOutputs_comm (a b : ℕ) :
    admissibleOutputs a b = admissibleOutputs b a := by
  ext c
  simp only [mem_admissibleOutputs, admissible_swap a b c]

@[simp] theorem admissibleOutputs_zero_left (b : ℕ) :
    admissibleOutputs 0 b = {b} := by
  ext c
  simp

theorem admissible_iff_output_index (a b c : ℕ) :
    Admissible a b c ↔ ∃ k ≤ min a b, c = max a b - min a b + 2 * k := by
  have ordered (a b c : ℕ) (hab : a ≤ b) :
      Admissible a b c ↔ ∃ k ≤ a, c = b - a + 2 * k := by
    unfold Admissible
    constructor
    · intro h
      exact ⟨(c - (b - a)) / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab, max_eq_right hab] using ordered a b c hab
  · rw [admissible_swap a b c]
    simpa only [min_eq_right hba, max_eq_left hba] using ordered b a c hba

theorem admissibleOutputs_eq_image (a b : ℕ) :
    admissibleOutputs a b =
      (Finset.range (min a b + 1)).image (fun k => max a b - min a b + 2 * k) := by
  ext c
  simp only [mem_admissibleOutputs, admissible_iff_output_index, Finset.mem_image,
    Finset.mem_range, Nat.lt_succ_iff, eq_comm]

private theorem sum_spinDim_range (gap m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), spinDim (gap + 2 * k)) = (m + 1) * (gap + m + 1) := by
  induction m with
  | zero => simp [spinDim]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, spinDim]
    ring

theorem coupling_dim (a b : ℕ) :
    (∑ c ∈ admissibleOutputs a b, spinDim c) = spinDim a * spinDim b := by
  rw [admissibleOutputs_eq_image, Finset.sum_image, sum_spinDim_range]
  · rw [Nat.sub_add_cancel (le_trans (min_le_left a b) (le_max_left a b))]
    rcases le_total a b with hab | hba
    · simp [spinDim, min_eq_left hab, max_eq_right hab]
    · simp [spinDim, min_eq_right hba, max_eq_left hba, Nat.mul_comm]
  · intro i _ j _ h
    change max a b - min a b + 2 * i = max a b - min a b + 2 * j at h
    omega

end SST.Penrose
