import Research.Penrose.TransferInstrument
import Mathlib.Data.Nat.Choose.Basic

/-! # Exact two-transfer fixture with donor and receiver labels 2, 2 -/

open scoped BigOperators

namespace SST.Penrose.TransferFixtures

abbrev State (m n : ℕ) := Fin (m+1) × Fin (n+1) → ℚ

def square (m n : ℕ) (ψ : State m n) : ℚ :=
  ∑ p, (ψ p)^2 / ((m.choose p.1.val : ℚ)*(n.choose p.2.val : ℚ))

def upper (m n : ℕ) (ψ : State (m+1) n) : State m (n+1) := fun p =>
  ∑ q, ψ q * (
    (if q.1.val=p.1.val ∧ q.2.val=p.2.val then ((m+1 : ℕ) - q.1.val : ℚ) / (m+1) else 0) +
    (if q.1.val=p.1.val+1 ∧ q.2.val+1=p.2.val then (q.1.val : ℚ)/(m+1) else 0))

def lower (m n : ℕ) (ψ : State (m+1) (n+1)) : State m n := fun p =>
  ∑ q, ψ q * (
    (if q.1.val=p.1.val ∧ q.2.val=p.2.val+1 then
      -(((m+1 : ℕ)-q.1.val : ℚ)*(q.2.val : ℚ))/((m+1)*(n+2)) else 0) +
    (if q.1.val=p.1.val+1 ∧ q.2.val=p.2.val then
      (q.1.val : ℚ)*(((n+1 : ℕ)-q.2.val : ℚ))/((m+1)*(n+2)) else 0))

def sharp : State 2 2 := fun p =>
  if p.1=0 ∧ p.2=1 then 1 else if p.1=1 ∧ p.2=0 then -1 else 0

def maximum : State 2 2 := fun p => if p.1=0 ∧ p.2=0 then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem sharp_raw_probabilities :
    square 2 2 sharp = 1 ∧
      square 1 3 (upper 1 2 sharp) = 1/3 ∧
      (3/2)*square 1 1 (lower 1 1 sharp) = 2/3 ∧
      square 0 4 (upper 0 3 (upper 1 2 sharp)) = 0 ∧
      (3/2)*square 0 2 (upper 0 1 (lower 1 1 sharp)) = 2/3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem maximal_raw_probabilities :
    square 2 2 maximum = 1 ∧
      square 1 3 (upper 1 2 maximum) = 1 ∧
      square 1 1 (lower 1 1 maximum) = 0 ∧
      square 0 4 (upper 0 3 (upper 1 2 maximum)) = 1 := by
  decide +kernel

theorem mixed_calibration :
    let μ : ℚ := ((1/3)+1)/2
    let pp : ℚ := (0+1)/2
    let mp : ℚ := ((2/3)+0)/2
    let a := transferSlopePlus 2 2
    let b := transferSlopeMinus 2 2
    ((pp-(1-a)*μ)/a-μ^2 = 1/9) ∧ (μ*(1-μ)-mp/b = 1/9) := by
  norm_num [transferSlopePlus, transferSlopeMinus]

end SST.Penrose.TransferFixtures
