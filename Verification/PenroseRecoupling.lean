import Research.Penrose.Recoupling
import Mathlib.Tactic

/-! # Four spin halves in the total doubled label two sector -/

open scoped BigOperators Matrix
open Matrix

namespace SST.Penrose.RecouplingFixtures

abbrev Frame := Matrix (Fin 4) (Fin 3) ℚ

-- Rows are ordered by the carrier of the single down spin.
def frameA : Frame := !![-1,-1/2,-1/3; 1,-1/2,-1/3; 0,1,-1/3; 0,0,1]
def frameB : Frame := !![-1,0,-1/2; 1,0,-1/2; 0,-1,1/2; 0,1,1/2]
def frameC : Frame := !![0,0,-1; 0,-1,1/3; -1,1/2,1/3; 1,1/2,1/3]
def frameD : Frame := !![0,0,-1; -1,-1/2,1/3; 1,-1/2,1/3; 0,1,1/3]
def frameE : Frame := !![0,-1,-1/3; -1,1/2,-1/3; 1,1/2,-1/3; 0,0,1]

def coefficient (target source : Frame) (i j : Fin 3) : ℚ :=
  (∑ k, target k i * source k j) / ∑ k, (target k i)^2

def step (target source : Frame) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of (coefficient target source)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem halfSpin_pentagon (i j : Fin 3) :
    (step frameC frameB * step frameB frameA) i j =
      (step frameC frameD * step frameD frameE * step frameE frameA) i j := by
  simp only [Matrix.mul_apply, step, Matrix.of_apply]
  decide +revert +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem halfSpin_nontrivial_entry : coefficient frameD frameE 1 2 = 8/9 := by
  decide +kernel

end SST.Penrose.RecouplingFixtures
