import Research.Penrose.TreeProjectors
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-! # Exact three-spin-half projector witness -/

open Matrix

namespace SST.Penrose.TreeFixtures

def excitation (i : Fin 8) : ℕ := i.val % 2 + i.val / 2 % 2 + i.val / 4

def swap12 (i : Fin 8) : ℕ := i.val % 2 + 2*(i.val / 4) + 4*(i.val / 2 % 2)

def entry (branch : Fin 3) (i j : Fin 8) : ℚ :=
  let identity : ℚ := if i=j then 1 else 0
  let swapped : ℚ := if swap12 i = j.val then 1 else 0
  let weight := excitation i
  let upper : ℚ := if weight = excitation j then (if weight=0 ∨ weight=3 then 1 else 1/3) else 0
  if branch=0 then (identity-swapped)/2
  else if branch=1 then (identity+swapped)/2-upper
  else upper

def branch (k : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of (entry k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem threeHalf_products (i j : Fin 3) (a b : Fin 8) :
    (branch i * branch j) a b = if i = j then branch i a b else 0 := by
  rw [Matrix.mul_apply]
  change (∑ k : Fin 8, entry i a k * entry j k b) = if i=j then entry i a b else 0
  decide +revert +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem threeHalf_complete (a b : Fin 8) :
    (branch 0 + branch 1 + branch 2) a b = (1 : Matrix (Fin 8) (Fin 8) ℚ) a b := by
  rw [Matrix.one_apply]
  change entry 0 a b + entry 1 a b + entry 2 a b = if a=b then 1 else 0
  decide +revert +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem threeHalf_traces :
    (branch 0).trace = 2 ∧ (branch 1).trace = 2 ∧ (branch 2).trace = 4 := by
  change (∑ k : Fin 8, entry 0 k k) = 2 ∧ (∑ k : Fin 8, entry 1 k k) = 2 ∧
    (∑ k : Fin 8, entry 2 k k) = 4
  decide +kernel

end SST.Penrose.TreeFixtures
