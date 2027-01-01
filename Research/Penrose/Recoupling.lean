import Research.Penrose.TreeProjectors
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-! # Exact recoupling as a change of orthonormal frame -/

open scoped Matrix

namespace SST.Penrose

variable {H A B C D E R : Type*} [CommRing R] [StarRing R] [Fintype H]

def recouple (target : Matrix H B R) (source : Matrix H A R) : Matrix B A R :=
  targetᴴ*source

theorem recoupling_adjoint (u : Matrix H A R) (v : Matrix H B R) :
    (recouple v u)ᴴ = recouple u v := by simp [recouple]

theorem recoupling_comp [Fintype B] (u : Matrix H A R) (v : Matrix H B R)
    (w : Matrix H C R) (hv : (v*vᴴ)*u=u) :
    recouple w v * recouple v u = recouple w u := by
  unfold recouple
  calc
    _ = wᴴ*((v*vᴴ)*u) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hv]

theorem recoupling_unitary [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (u : Matrix H A R) (v : Matrix H B R) (hu : uᴴ*u=1) (hv : vᴴ*v=1)
    (hspan : u*uᴴ=v*vᴴ) :
    (recouple v u)ᴴ*recouple v u=1 ∧ recouple v u*(recouple v u)ᴴ=1 := by
  rw [recoupling_adjoint]
  have hvu : (v*vᴴ)*u=u := by rw [← hspan, Matrix.mul_assoc, hu, Matrix.mul_one]
  have huv : (u*uᴴ)*v=v := by rw [hspan, Matrix.mul_assoc, hv, Matrix.mul_one]
  constructor
  · rw [recoupling_comp _ _ _ hvu, recouple, hu]
  · rw [recoupling_comp _ _ _ huv, recouple, hv]

/-- Five complete frames of the same sector give the two pentagon routes. -/
theorem recoupling_pentagon [Fintype B] [Fintype D] [Fintype E]
    (u : Matrix H A R) (v : Matrix H B R) (w : Matrix H C R)
    (x : Matrix H D R) (y : Matrix H E R)
    (hv : (v*vᴴ)*u=u) (hx : (x*xᴴ)*u=u) (hy : (y*yᴴ)*u=u) :
    recouple w v * recouple v u = recouple w x * recouple x y * recouple y u := by
  rw [recoupling_comp _ _ _ hv, Matrix.mul_assoc,
    recoupling_comp _ _ _ hy, recoupling_comp _ _ _ hx]

end SST.Penrose
