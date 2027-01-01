import Research.Penrose.TransferInstrument
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! # The signature-(2,2) twistor form and finite latent readout -/

open scoped BigOperators

namespace SST.Penrose.OperationalGeometry

abbrev Twistor := Fin 4 → ℂ

def twistorInner (x y : Twistor) : ℂ :=
  star (x 0)*y 0+star (x 1)*y 1-star (x 2)*y 2-star (x 3)*y 3

theorem twistor_inner_hermitian (x y : Twistor) :
    twistorInner y x = star (twistorInner x y) := by
  simp [twistorInner, mul_comm]

theorem twistor_plane_expansion (x y : Twistor) (a b : ℂ) :
    twistorInner (a • x+b • y) (a • x+b • y) =
      star a*a*twistorInner x x + star a*b*twistorInner x y +
        star b*a*twistorInner y x + star b*b*twistorInner y y := by
  simp [twistorInner]
  ring

theorem null_plane_iff_pair_orthogonal (x y : Twistor) (hx : twistorInner x x=0)
    (hy : twistorInner y y=0) :
    (∀ a b : ℂ, twistorInner (a • x+b • y) (a • x+b • y)=0) ↔ twistorInner x y=0 := by
  have hxy := twistor_inner_hermitian x y
  constructor
  · intro h
    have hr := h 1 1
    have hi := h 1 Complex.I
    rw [twistor_plane_expansion, hx, hy, hxy] at hr hi
    let c := twistorInner x y
    have hr' : c + star c = 0 := by simpa [c] using hr
    have hi' : Complex.I*c+star Complex.I*star c=0 := by simpa [c] using hi
    apply Complex.ext
    · have hreal := congrArg Complex.re hr'
      simp [Complex.add_re] at hreal
      simpa [c] using hreal
    · have him := congrArg Complex.re hi'
      simp [Complex.add_re, Complex.mul_re] at him
      simpa [c] using him
  · intro h a b
    simp [twistor_plane_expansion,hx,hy,hxy,h]

theorem twistor_phase_preserves_norm (x : Twistor) (a : ℂ) (h : star a*a=1) :
    twistorInner (a • x) (a • x) = twistorInner x x := by
  have he := twistor_plane_expansion x 0 a 0
  rw [h] at he
  simpa using he

def nullExampleY : Twistor := fun i => if i=0 ∨ i=2 then 1 else 0
def nullExampleZ : Twistor := fun i => if i=0 then 1 else if i=2 then -1 else 0
def orthogonalExample : Twistor := fun i => if i=1 ∨ i=3 then 1 else 0

theorem nonorthogonal_null_pair_witness :
    twistorInner nullExampleY nullExampleY=0 ∧ twistorInner nullExampleZ nullExampleZ=0 ∧
      twistorInner nullExampleY nullExampleZ=2 ∧
      twistorInner (nullExampleY+nullExampleZ) (nullExampleY+nullExampleZ)=4 ∧
      twistorInner nullExampleY orthogonalExample=0 ∧
      twistorInner orthogonalExample orthogonalExample=0 := by
  norm_num [twistorInner,nullExampleY,nullExampleZ,orthogonalExample,Fin.ext_iff]

theorem latent_repeat_covariance {I : Type*} [Fintype I] (mass q : I → ℚ) (μ : ℚ)
    (hprob : ∑ i, mass i=1) (hμ : ∑ i, mass i*q i=μ) (hm : ∀ i, 0 ≤ mass i) :
    0 ≤ (∑ i, mass i*q i^2)-μ^2 ∧
      ((∑ i, mass i*q i^2)-μ^2=0 ↔ ∀ i, mass i ≠ 0 → q i=μ) := by
  rw [← transfer_variance_centered mass q μ hprob hμ]
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _),
    transfer_variance_zero_support mass q μ hm⟩

theorem same_single_probability_different_joint_witness :
    (((1/2 : ℚ)*0+(1/2)*1)=1/2) ∧
      ((1/2 : ℚ)^2=1/4) ∧
      ((1/2 : ℚ)*0^2+(1/2)*1^2=1/2) := by norm_num

end SST.Penrose.OperationalGeometry
