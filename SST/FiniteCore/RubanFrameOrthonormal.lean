import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SST.FiniteCore.RubanAnalytic
import SST.FiniteCore.RubanFraming
import SST.Vorticity.Helicity

/-!
# S1.1 — Orthonormal Ruban frame (RC6.3)

Independent proof block: Frenet-style frame `(T,N,B)` for the analytic Ruban
centerline, plus orthonormality of the rotated normal
`N_χ = cos χ · N + sin χ · B` for every real phase (hence every integer winding).

Strategy: use Euclidean / cross-product identities on `ofLp` coordinates; avoid
re-expanding the full Ruban parametrization wherever vector algebra suffices.
-/

namespace SST.FiniteCore

open Real Matrix
open scoped InnerProductSpace ContDiff

/-! ### Cross-product bridge to `ofLp` coordinates -/

theorem ofLp_fromCoordinates (c : Helicity.Coordinates) :
    (Helicity.fromCoordinates c).ofLp = c :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).apply_symm_apply c

theorem euclidCross_ofLp (v w : EulerSpace3) :
    (euclidCross v w).ofLp = v.ofLp ⨯₃ w.ofLp := by
  simp [euclidCross, ofLp_fromCoordinates]

theorem inner_eq_dot_ofLp (u v : EulerSpace3) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem norm_sq_eq_dot_ofLp (v : EulerSpace3) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot_ofLp]

theorem inner_euclidCross (u v w : EulerSpace3) :
    ⟪u, euclidCross v w⟫_ℝ = u.ofLp ⬝ᵥ (v.ofLp ⨯₃ w.ofLp) := by
  rw [inner_eq_dot_ofLp, euclidCross_ofLp]

theorem inner_self_euclidCross (v w : EulerSpace3) :
    ⟪euclidCross v w, euclidCross v w⟫_ℝ =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 := by
  rw [inner_eq_dot_ofLp, euclidCross_ofLp, cross_dot_cross, ← norm_sq_eq_dot_ofLp,
    ← norm_sq_eq_dot_ofLp, ← inner_eq_dot_ofLp]
  ring_nf
  -- cross_dot_cross yields ‖v‖²‖w‖² - (v·w)(w·v); commute the dots
  have hcomm : w.ofLp ⬝ᵥ v.ofLp = v.ofLp ⬝ᵥ w.ofLp := dotProduct_comm _ _
  have hinter : v.ofLp ⬝ᵥ w.ofLp = ⟪v, w⟫_ℝ := (inner_eq_dot_ofLp v w).symm
  simp [hcomm, hinter]
  ring

theorem inner_left_euclidCross_self (v w : EulerSpace3) :
    ⟪v, euclidCross v w⟫_ℝ = 0 := by
  rw [inner_euclidCross]
  calc
    v.ofLp ⬝ᵥ (v.ofLp ⨯₃ w.ofLp)
        = v.ofLp ⬝ᵥ (w.ofLp ⨯₃ v.ofLp) := by
          rw [triple_product_permutation]
      _ = w.ofLp ⬝ᵥ (v.ofLp ⨯₃ v.ofLp) := by
          rw [triple_product_permutation]
      _ = 0 := by rw [cross_self, dotProduct_zero]

theorem inner_right_euclidCross_self (v w : EulerSpace3) :
    ⟪w, euclidCross v w⟫_ℝ = 0 :=
  (inner_euclidCross w v w).trans (dot_cross_self v.ofLp w.ofLp)

theorem norm_euclidCross_of_orthogonal {v w : EulerSpace3}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0) :
    ‖euclidCross v w‖ = 1 := by
  have h := inner_self_euclidCross v w
  rw [real_inner_self_eq_norm_sq, hv, hw, hvw] at h
  have hsq : ‖euclidCross v w‖ ^ 2 = (1 : ℝ) ^ 2 := by
    convert h using 1
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem orientation_euclidCross {v w : EulerSpace3}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0) :
    ⟪euclidCross v w, euclidCross v w⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_euclidCross_of_orthogonal hv hw hvw, one_pow]

/-! ### Native frame `(T,N,B)` -/

theorem rubanTorusNormal_norm (t : ℝ) : ‖rubanTorusNormal t‖ = 1 :=
  ((rubanTorusNormal_geometry 1 0).2.2 t).1

theorem rubanBinormal_norm {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanBinormal R0 b t‖ = 1 :=
  norm_euclidCross_of_orthogonal
    (rubanUnitTangent_norm (R0 := R0) (b := b) (t := t) hR0 hb)
    (rubanTorusNormal_norm t)
    (rubanUnitTangent_orthogonal_normal (R0 := R0) (b := b) (t := t) hR0 hb)

theorem rubanBinormal_orthogonal_tangent {R0 b t : ℝ} :
    ⟪rubanUnitTangent R0 b t, rubanBinormal R0 b t⟫_ℝ = 0 := by
  simpa [rubanBinormal] using
    inner_left_euclidCross_self (rubanUnitTangent R0 b t) (rubanTorusNormal t)

theorem rubanBinormal_orthogonal_normal {R0 b t : ℝ} :
    ⟪rubanTorusNormal t, rubanBinormal R0 b t⟫_ℝ = 0 := by
  simpa [rubanBinormal] using
    inner_right_euclidCross_self (rubanUnitTangent R0 b t) (rubanTorusNormal t)

theorem rubanFrame_orientation {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ⟪rubanBinormal R0 b t, euclidCross (rubanUnitTangent R0 b t) (rubanTorusNormal t)⟫_ℝ = 1 := by
  simp only [rubanBinormal]
  exact orientation_euclidCross
    (rubanUnitTangent_norm hR0 hb) (rubanTorusNormal_norm t)
    (rubanUnitTangent_orthogonal_normal hR0 hb)

/-- Package: pairwise orthonormal right-handed frame at each parameter. -/
theorem rubanFrame_orthonormal {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanUnitTangent R0 b t‖ = 1 ∧
      ‖rubanTorusNormal t‖ = 1 ∧
      ‖rubanBinormal R0 b t‖ = 1 ∧
      ⟪rubanUnitTangent R0 b t, rubanTorusNormal t⟫_ℝ = 0 ∧
      ⟪rubanUnitTangent R0 b t, rubanBinormal R0 b t⟫_ℝ = 0 ∧
      ⟪rubanTorusNormal t, rubanBinormal R0 b t⟫_ℝ = 0 ∧
      ⟪rubanBinormal R0 b t,
          euclidCross (rubanUnitTangent R0 b t) (rubanTorusNormal t)⟫_ℝ = 1 :=
  ⟨rubanUnitTangent_norm hR0 hb, rubanTorusNormal_norm t, rubanBinormal_norm hR0 hb,
    rubanUnitTangent_orthogonal_normal hR0 hb, rubanBinormal_orthogonal_tangent,
    rubanBinormal_orthogonal_normal, rubanFrame_orientation hR0 hb⟩

/-! ### Rotated normal frame (reusable; applies to every winding) -/

/-- Rotated normal in the `(N,B)` plane. -/
noncomputable def rotatedNormal (N B : EulerSpace3) (χ : ℝ) : EulerSpace3 :=
  Real.cos χ • N + Real.sin χ • B

/-- Companion binormal with the same orientation. -/
noncomputable def rotatedBinormal (N B : EulerSpace3) (χ : ℝ) : EulerSpace3 :=
  (-Real.sin χ) • N + Real.cos χ • B

private theorem norm_sq_add_orthogonal {N B : EulerSpace3} {a b : ℝ}
    (hN : ‖N‖ = 1) (hB : ‖B‖ = 1) (hNB : ⟪N, B⟫_ℝ = 0) :
    ‖a • N + b • B‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hN2 : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hB2 : ⟪B, B⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBN : ⟪B, N⟫_ℝ = 0 := by rw [real_inner_comm, hNB]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hN2, hB2, hNB, hBN]
  ring

theorem rotatedNormal_unit {N B : EulerSpace3} {χ : ℝ}
    (hN : ‖N‖ = 1) (hB : ‖B‖ = 1) (hNB : ⟪N, B⟫_ℝ = 0) :
    ‖rotatedNormal N B χ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [rotatedNormal, norm_sq_add_orthogonal hN hB hNB, Real.cos_sq_add_sin_sq, one_pow]

theorem rotatedNormal_orthogonal_tangent {T N B : EulerSpace3} {χ : ℝ}
    (hTN : ⟪T, N⟫_ℝ = 0) (hTB : ⟪T, B⟫_ℝ = 0) :
    ⟪T, rotatedNormal N B χ⟫_ℝ = 0 := by
  simp [rotatedNormal, inner_add_right, real_inner_smul_right, hTN, hTB]

theorem rotatedBinormal_unit {N B : EulerSpace3} {χ : ℝ}
    (hN : ‖N‖ = 1) (hB : ‖B‖ = 1) (hNB : ⟪N, B⟫_ℝ = 0) :
    ‖rotatedBinormal N B χ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have h := norm_sq_add_orthogonal (N := N) (B := B) (a := -Real.sin χ) (b := Real.cos χ)
    hN hB hNB
  rw [rotatedBinormal, h]
  ring_nf
  exact Real.sin_sq_add_cos_sq χ

theorem rotatedBinormal_orthogonal_tangent {T N B : EulerSpace3} {χ : ℝ}
    (hTN : ⟪T, N⟫_ℝ = 0) (hTB : ⟪T, B⟫_ℝ = 0) :
    ⟪T, rotatedBinormal N B χ⟫_ℝ = 0 := by
  simp [rotatedBinormal, inner_add_right, real_inner_smul_right, hTN, hTB]

theorem rotatedNormal_orthogonal_rotatedBinormal {N B : EulerSpace3} {χ : ℝ}
    (hN : ‖N‖ = 1) (hB : ‖B‖ = 1) (hNB : ⟪N, B⟫_ℝ = 0) :
    ⟪rotatedNormal N B χ, rotatedBinormal N B χ⟫_ℝ = 0 := by
  have hN2 : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hB2 : ⟪B, B⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBN : ⟪B, N⟫_ℝ = 0 := by rw [real_inner_comm, hNB]
  unfold rotatedNormal rotatedBinormal
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hN2, hB2, hNB, hBN]
  ring

theorem rotated_frame_orthonormal {T N B : EulerSpace3} {χ : ℝ}
    (_hT : ‖T‖ = 1) (hN : ‖N‖ = 1) (hB : ‖B‖ = 1)
    (hTN : ⟪T, N⟫_ℝ = 0) (hTB : ⟪T, B⟫_ℝ = 0) (hNB : ⟪N, B⟫_ℝ = 0) :
    ‖rotatedNormal N B χ‖ = 1 ∧
      ‖rotatedBinormal N B χ‖ = 1 ∧
      ⟪T, rotatedNormal N B χ⟫_ℝ = 0 ∧
      ⟪T, rotatedBinormal N B χ⟫_ℝ = 0 ∧
      ⟪rotatedNormal N B χ, rotatedBinormal N B χ⟫_ℝ = 0 :=
  ⟨rotatedNormal_unit hN hB hNB, rotatedBinormal_unit hN hB hNB,
    rotatedNormal_orthogonal_tangent hTN hTB, rotatedBinormal_orthogonal_tangent hTN hTB,
    rotatedNormal_orthogonal_rotatedBinormal hN hB hNB⟩

/-! ### Apply rotation to Ruban angular winding -/

theorem rubanTwistedNormal_eq_rotated (R0 b : ℝ) (m : ℤ) (t : ℝ) :
    rubanTwistedNormal_angular R0 b m t =
      rotatedNormal (rubanTorusNormal t) (rubanBinormal R0 b t)
        (rubanAngularWindingPhase m t) :=
  rfl

theorem rubanTwistedNormal_unit {R0 b : ℝ} {m : ℤ} {t : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanTwistedNormal_angular R0 b m t‖ = 1 := by
  rw [rubanTwistedNormal_eq_rotated]
  exact rotatedNormal_unit (rubanTorusNormal_norm t) (rubanBinormal_norm hR0 hb)
    rubanBinormal_orthogonal_normal

theorem rubanTwistedNormal_orthogonal_tangent {R0 b : ℝ} {m : ℤ} {t : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    ⟪rubanUnitTangent R0 b t, rubanTwistedNormal_angular R0 b m t⟫_ℝ = 0 := by
  rw [rubanTwistedNormal_eq_rotated]
  exact rotatedNormal_orthogonal_tangent
    (rubanUnitTangent_orthogonal_normal hR0 hb) rubanBinormal_orthogonal_tangent

theorem rubanTwistedNormal_frame {R0 b : ℝ} {m : ℤ} {t : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanTwistedNormal_angular R0 b m t‖ = 1 ∧
      ⟪rubanUnitTangent R0 b t, rubanTwistedNormal_angular R0 b m t⟫_ℝ = 0 :=
  ⟨rubanTwistedNormal_unit hR0 hb, rubanTwistedNormal_orthogonal_tangent hR0 hb⟩

/-! ### Smoothness / periodicity hooks reused from analytic geometry -/

theorem rubanCenterline_periodic_frame (R0 b t : ℝ) :
    rubanCenterline R0 b (t + 2 * Real.pi) = rubanCenterline R0 b t :=
  rubanCenterline_periodic R0 b t

theorem rubanTorusNormal_periodic (t : ℝ) :
    rubanTorusNormal (t + 2 * Real.pi) = rubanTorusNormal t :=
  (rubanTorusNormal_geometry 1 0).1 t

theorem rubanTorusNormal_contDiff' : ContDiff ℝ ∞ rubanTorusNormal :=
  (rubanTorusNormal_geometry 1 0).2.1

theorem rubanCenterline_contDiff' (R0 b : ℝ) : ContDiff ℝ ∞ (rubanCenterline R0 b) := by
  unfold rubanCenterline
  fun_prop

/-! ### Apply rotation to Ruban equal-arclength winding -/

theorem rubanTwistedNormal_arclength_eq_rotated (R0 b : ℝ) (m : ℤ) (t : ℝ) :
    rubanTwistedNormal_arclength R0 b m t =
      rotatedNormal (rubanTorusNormal t) (rubanBinormal R0 b t)
        (rubanArclengthWindingPhase b m t) :=
  rfl

theorem rubanTwistedNormal_arclength_unit {R0 b : ℝ} {m : ℤ} {t : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanTwistedNormal_arclength R0 b m t‖ = 1 := by
  rw [rubanTwistedNormal_arclength_eq_rotated]
  exact rotatedNormal_unit (rubanTorusNormal_norm t) (rubanBinormal_norm hR0 hb)
    rubanBinormal_orthogonal_normal

theorem rubanTwistedNormal_arclength_orthogonal_tangent {R0 b : ℝ} {m : ℤ} {t : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    ⟪rubanUnitTangent R0 b t, rubanTwistedNormal_arclength R0 b m t⟫_ℝ = 0 := by
  rw [rubanTwistedNormal_arclength_eq_rotated]
  exact rotatedNormal_orthogonal_tangent
    (rubanUnitTangent_orthogonal_normal hR0 hb) rubanBinormal_orthogonal_tangent

theorem rubanTwistedNormal_arclength_frame {R0 b : ℝ} {m : ℤ} {t : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanTwistedNormal_arclength R0 b m t‖ = 1 ∧
      ⟪rubanUnitTangent R0 b t, rubanTwistedNormal_arclength R0 b m t⟫_ℝ = 0 :=
  ⟨rubanTwistedNormal_arclength_unit hR0 hb, rubanTwistedNormal_arclength_orthogonal_tangent hR0 hb⟩

/-- S1.1 status: native frame + rotated normals kernel-checked.
ContDiff of unit tangent / binormal supplied in `RubanFraming` (Amendment G). -/
def rubanS11Status : String :=
  "S1.1_KERNEL_FRAME_AND_ROTATED_NORMAL_OK_T_B_CONTDIFF_IN_FRAMING"

theorem rubanS11Status_recorded :
    rubanS11Status =
      "S1.1_KERNEL_FRAME_AND_ROTATED_NORMAL_OK_T_B_CONTDIFF_IN_FRAMING" :=
  rfl

end SST.FiniteCore
