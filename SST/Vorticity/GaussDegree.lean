import SST.Vorticity.ThinTubeHelicity
import Mathlib.MeasureTheory.Measure.WithDensity

namespace SST.ThinTube

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Topology

noncomputable section

abbrev Parameters := ℝ × ℝ

def parameterArea : Measure Parameters := parameterMeasure.prod parameterMeasure

def parameterSquare : Set Parameters := parameterInterval ×ˢ parameterInterval

/-- Use second minus first, with the first parameter preceding the second.
This realizes the sign convention of the Biot–Savart kernel in T011. -/
def gaussDifference (C D : Core) (z : Parameters) : Space :=
  D.position z.2 - C.position z.1

def gaussMap (C D : Core) (z : Parameters) : Space :=
  ‖gaussDifference C D z‖⁻¹ • gaussDifference C D z

def radialDerivative (d w : Space) : Space :=
  ‖d‖⁻¹ • w - (⟪d, w⟫_ℝ / ‖d‖ ^ 3) • d

private theorem gaussDifference_ne_zero {C D : Core} {δ : ℝ} (h : Separated C D δ)
    {z : Parameters} (hz : z ∈ parameterSquare) : gaussDifference C D z ≠ 0 := by
  have hnorm := h.2 z.1 hz.1 z.2 hz.2
  rw [norm_sub_rev] at hnorm
  exact norm_ne_zero_iff.mp (ne_of_gt (h.1.trans_le hnorm))

theorem gaussMap_mem_unitSphere {C D : Core} {δ : ℝ} (h : Separated C D δ)
    {z : Parameters} (hz : z ∈ parameterSquare) :
    gaussMap C D z ∈ Metric.sphere (0 : Space) 1 := by
  have hn := norm_ne_zero_iff.mpr (gaussDifference_ne_zero h hz)
  simp [gaussMap, norm_smul, hn]

private theorem hasDerivAt_radial {f : ℝ → Space} {w : Space} {s : ℝ}
    (hf : HasDerivAt f w s) (h0 : f s ≠ 0) :
    HasDerivAt (fun z => ‖f z‖⁻¹ • f z) (radialDerivative (f s) w) s := by
  have hn : ‖f s‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hNorm : HasDerivAt (fun z => ‖f z‖) (⟪f s, w⟫_ℝ / ‖f s‖) s := by
    have hsq := hf.norm_sq.sqrt (by positivity [norm_pos_iff.mpr h0])
    simp only [Real.sqrt_sq (norm_nonneg _)] at hsq
    convert hsq using 1
    field_simp
  have hInv : HasDerivAt (fun z => ‖f z‖⁻¹) (-(⟪f s, w⟫_ℝ / ‖f s‖ ^ 3)) s := by
    convert hNorm.inv hn using 1 <;> try rfl
    field_simp
  change HasDerivAt ((fun z => ‖f z‖⁻¹) • f) (radialDerivative (f s) w) s
  convert hInv.smul hf using 1 <;> first
  | rfl
  | simp only [radialDerivative, neg_smul, sub_eq_add_neg]

theorem gaussMap_hasDerivAt_fst {C D : Core} {δ : ℝ} (h : Separated C D δ)
    {s t : ℝ} (hs : s ∈ parameterInterval) (ht : t ∈ parameterInterval) :
    HasDerivAt (fun x => gaussMap C D (x, t))
      (radialDerivative (gaussDifference C D (s, t)) (-C.tangent s)) s := by
  have hd := (hasDerivAt_const s (D.position t)).sub (C.hasDerivAt s hs)
  rw [zero_sub] at hd
  exact hasDerivAt_radial hd (gaussDifference_ne_zero h ⟨hs, ht⟩)

theorem gaussMap_hasDerivAt_snd {C D : Core} {δ : ℝ} (h : Separated C D δ)
    {s t : ℝ} (hs : s ∈ parameterInterval) (ht : t ∈ parameterInterval) :
    HasDerivAt (fun x => gaussMap C D (s, x))
      (radialDerivative (gaussDifference C D (s, t)) (D.tangent t)) t := by
  exact hasDerivAt_radial ((D.hasDerivAt t ht).sub_const (C.position s))
    (gaussDifference_ne_zero h ⟨hs, ht⟩)

def gaussJacobian (C D : Core) (z : Parameters) : ℝ :=
  let d := gaussDifference C D z
  (gaussMap C D z).ofLp ⬝ᵥ
    ((radialDerivative d (-C.tangent z.1)).ofLp ⨯₃ (radialDerivative d (D.tangent z.2)).ofLp)

theorem gaussJacobian_eq_derivatives {C D : Core} {δ : ℝ} (h : Separated C D δ)
    {s t : ℝ} (hs : s ∈ parameterInterval) (ht : t ∈ parameterInterval) :
    gaussJacobian C D (s, t) = (gaussMap C D (s, t)).ofLp ⬝ᵥ
      ((deriv (fun x => gaussMap C D (x, t)) s).ofLp ⨯₃
        (deriv (fun x => gaussMap C D (s, x)) t).ofLp) := by
  rw [(gaussMap_hasDerivAt_fst h hs ht).deriv, (gaussMap_hasDerivAt_snd h hs ht).deriv]
  rfl

private theorem radial_triple (d u v : Space) :
    (‖d‖⁻¹ • d).ofLp ⬝ᵥ ((radialDerivative d u).ofLp ⨯₃ (radialDerivative d v).ofLp) =
      (d.ofLp ⬝ᵥ (u.ofLp ⨯₃ v.ofLp)) / ‖d‖ ^ 3 := by
  simp only [radialDerivative, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem gaussJacobian_eq_kernel (C D : Core) (z : Parameters) :
    gaussJacobian C D z = (4 * Real.pi) *
      gaussKernel (C.position z.1) (C.tangent z.1) (D.position z.2) (D.tangent z.2) := by
  unfold gaussJacobian gaussMap
  rw [radial_triple, gaussKernel_eq_triple]
  unfold gaussDifference
  rw [norm_sub_rev (D.position z.2) (C.position z.1)]
  have hNeg : (D.position z.2 - C.position z.1).ofLp = -(C.position z.1 - D.position z.2).ofLp := by
    rw [← WithLp.ofLp_neg, neg_sub]
  rw [hNeg, WithLp.ofLp_neg, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, neg_neg]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  calc
    _ = _ := by
      have h : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [h]

theorem ae_parameterSquare : ∀ᵐ z ∂parameterArea, z ∈ parameterSquare := by
  have hI : MeasurableSet parameterInterval := measurableSet_Icc
  have hMem : ∀ᵐ s ∂parameterMeasure, s ∈ parameterInterval := ae_restrict_mem hI
  rw [parameterArea, parameterSquare, Measure.ae_prod_mem_iff_ae_ae_mem (hI.prod hI)]
  filter_upwards [hMem] with s hs
  filter_upwards [hMem] with t ht
  exact ⟨hs, ht⟩

theorem gaussLinking_eq_integral_jacobian (C D : Core) :
    gaussLinking C D = (∫ z, gaussJacobian C D z ∂parameterArea) / (4 * Real.pi) := by
  simp_rw [gaussJacobian_eq_kernel, integral_const_mul]
  unfold gaussLinking parameterArea
  change _ = (4 * Real.pi * _) / (4 * Real.pi)
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity : 4 * Real.pi ≠ 0)]
  rfl

theorem gaussMap_identifies_edges (C D : Core) :
    (∀ t, gaussMap C D (0, t) = gaussMap C D (1, t)) ∧
      ∀ s, gaussMap C D (s, 0) = gaussMap C D (s, 1) := by
  constructor
  · intro t
    simp only [gaussMap, gaussDifference, C.closed]
  · intro s
    simp only [gaussMap, gaussDifference, D.closed]

/-- The Gauss Jacobian vanishes at every point of the parameter square for a pair lying in one
horizontal plane with horizontal tangents. -/
theorem gaussJacobian_eq_zero_of_coplanar_pointwise {C D : Core} {height : ℝ}
    (hC : ∀ s ∈ parameterInterval, C.position s 2 = height ∧ C.tangent s 2 = 0)
    (hD : ∀ t ∈ parameterInterval, D.position t 2 = height ∧ D.tangent t 2 = 0)
    {z : Parameters} (hz : z ∈ parameterSquare) : gaussJacobian C D z = 0 := by
  have hc := hC z.1 hz.1
  have hd := hD z.2 hz.2
  have hDiff : ((C.position z.1 - D.position z.2).ofLp) 2 = 0 := by
    rw [PiLp.sub_apply, hc.1, hd.1, sub_self]
  have hv : (C.tangent z.1).ofLp 2 = 0 := hc.2
  have hw : (D.tangent z.2).ofLp 2 = 0 := hd.2
  rw [gaussJacobian_eq_kernel, gaussKernel_eq_triple]
  simp only [cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  simp [hDiff, hv, hw]

/-- A coplanar pair with tangent vectors in the same horizontal plane has zero Gauss integral. -/
theorem gaussLinking_eq_zero_of_coplanar {C D : Core} {height : ℝ}
    (hC : ∀ s ∈ parameterInterval, C.position s 2 = height ∧ C.tangent s 2 = 0)
    (hD : ∀ t ∈ parameterInterval, D.position t 2 = height ∧ D.tangent t 2 = 0) :
    gaussLinking C D = 0 := by
  have hZero : (fun z => gaussJacobian C D z) =ᵐ[parameterArea] fun _ => 0 := by
    filter_upwards [ae_parameterSquare] with z hz
    exact gaussJacobian_eq_zero_of_coplanar_pointwise hC hD hz
  rw [gaussLinking_eq_integral_jacobian, integral_congr_ae hZero, integral_zero, zero_div]

private theorem gaussJacobian_integrable {C D : Core} {δ : ℝ} (h : Separated C D δ) :
    Integrable (gaussJacobian C D) parameterArea := by
  have hK : IsCompact parameterSquare := isCompact_Icc.prod isCompact_Icc
  have : IsProbabilityMeasure parameterArea := by unfold parameterArea; infer_instance
  rw [← Measure.restrict_eq_self_of_ae_mem ae_parameterSquare]
  refine ContinuousOn.integrableOn_compact hK ?_
  intro q hq
  let g (z : Parameters) := (C.position z.1, C.tangent z.1, D.position z.2)
  have hg : Continuous g := (C.continuous_position.comp continuous_fst).prodMk
    ((C.continuous_tangent.comp continuous_fst).prodMk (D.continuous_position.comp continuous_snd))
  have hne : C.position q.1 ≠ D.position q.2 :=
    (sub_ne_zero.mp (gaussDifference_ne_zero h hq)).symm
  have hB := (continuousAt_biotSavartKernel (g q) hne).comp hg.continuousAt
  have hInner : ContinuousAt (fun z : Parameters =>
      ⟪biotSavartKernel (C.position z.1) (C.tangent z.1) (D.position z.2), D.tangent z.2⟫_ℝ) q :=
    hB.inner (D.continuous_tangent.comp continuous_snd).continuousAt
  have hCont : ContinuousAt (fun z : Parameters => (4 * Real.pi) *
      gaussKernel (C.position z.1) (C.tangent z.1) (D.position z.2) (D.tangent z.2)) q :=
    continuousAt_const.mul hInner
  have hEq : gaussJacobian C D = fun z => (4 * Real.pi) *
      gaussKernel (C.position z.1) (C.tangent z.1) (D.position z.2) (D.tangent z.2) :=
    funext (gaussJacobian_eq_kernel C D)
  rw [hEq]
  exact hCont.continuousWithinAt

/-- Sum of orientation signs of sheets whose image contains the target point. -/
def sheetCount {n : ℕ} (image : Fin n → Set Space) (sign : Fin n → ℤ) (y : Space) : ℤ :=
  ∑ i, (image i).indicator (fun _ => sign i) y

/-- Finite change-of-variables data for a degree computation. The sphere area measure,
local absolute-Jacobian change of variables, and a.e. constancy of the signed regular
fiber count are explicit inputs. The integral of the signed Jacobian is not a field. -/
structure GaussDegreeData (C D : Core) where
  area : Measure Space
  area_total : area univ = ENNReal.ofReal (4 * Real.pi)
  area_supported : ∀ᵐ y ∂area, y ∈ Metric.sphere (0 : Space) 1
  n : ℕ
  source : Fin n → Set Parameters
  image : Fin n → Set Space
  sign : Fin n → ℤ
  source_measurable : ∀ i, MeasurableSet (source i)
  image_measurable : ∀ i, MeasurableSet (image i)
  source_disjoint : Pairwise (fun i j => Disjoint (source i) (source j))
  source_inside : ∀ i, source i ⊆ parameterSquare
  source_coverage : ∀ᵐ z ∂parameterArea, gaussJacobian C D z ≠ 0 → ∃ i, z ∈ source i
  bijective : ∀ i, Set.BijOn (gaussMap C D) (source i) (image i)
  unit_sign : ∀ i, sign i = 1 ∨ sign i = -1
  signed_jacobian : ∀ i z, z ∈ source i →
    gaussJacobian C D z = (sign i : ℝ) * |gaussJacobian C D z|
  change_area : ∀ i, MeasurePreserving (gaussMap C D)
    ((parameterArea.restrict (source i)).withDensity (fun z => ENNReal.ofReal |gaussJacobian C D z|))
    (area.restrict (image i))
  regularValue : Space
  regularValue_on_sphere : regularValue ∈ Metric.sphere (0 : Space) 1
  regular_fiber : ∀ z ∈ parameterSquare, gaussMap C D z = regularValue →
    z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ gaussJacobian C D z ≠ 0 ∧ ∃ i, z ∈ source i
  count_constant : ∀ᵐ y ∂area, sheetCount image sign y = sheetCount image sign regularValue

def GaussDegreeData.degree {C D : Core} (data : GaussDegreeData C D) : ℤ :=
  sheetCount data.image data.sign data.regularValue

private theorem absolute_area {C D : Core} (data : GaussDegreeData C D)
    (hj : Integrable (gaussJacobian C D) parameterArea) (i : Fin data.n) :
    (∫ z in data.source i, |gaussJacobian C D z| ∂parameterArea) = data.area.real (data.image i) := by
  let ν := (parameterArea.restrict (data.source i)).withDensity
    (fun z => ENNReal.ofReal |gaussJacobian C D z|)
  have hMass := congrArg (fun μ : Measure Space => μ univ) (data.change_area i).map_eq
  change Measure.map (gaussMap C D) ν univ = data.area.restrict (data.image i) univ at hMass
  rw [Measure.map_apply (data.change_area i).measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at hMass
  have hi : Integrable (fun z => |gaussJacobian C D z|) (parameterArea.restrict (data.source i)) :=
    hj.abs.integrableOn
  have hn : ∀ᵐ z ∂parameterArea.restrict (data.source i), 0 ≤ |gaussJacobian C D z| :=
    ae_of_all _ fun _ => abs_nonneg _
  change (parameterArea.restrict (data.source i)).withDensity
    (fun z => ENNReal.ofReal |gaussJacobian C D z|) univ = data.area (data.image i) at hMass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hMass
  have hMass' : ENNReal.ofReal (∫ z in data.source i, |gaussJacobian C D z| ∂parameterArea) =
      data.area (data.image i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hn, hMass]
  rw [measureReal_def, ← hMass', ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]

private theorem jacobian_integral_as_count {C D : Core} {δ : ℝ} (h : Separated C D δ)
    (data : GaussDegreeData C D) :
    (∫ z, gaussJacobian C D z ∂parameterArea) = ∫ y, (sheetCount data.image data.sign y : ℝ) ∂data.area := by
  classical
  let S (i : Fin data.n) : Parameters → ℝ :=
    (data.source i).indicator (fun z => (data.sign i : ℝ) * |gaussJacobian C D z|)
  let T (i : Fin data.n) : Space → ℝ :=
    (data.image i).indicator (fun _ => (data.sign i : ℝ))
  have hJ := gaussJacobian_integrable h
  have hS (i : Fin data.n) : Integrable (S i) parameterArea :=
    (hJ.abs.const_mul _).indicator (data.source_measurable i)
  have hFinite : IsFiniteMeasure data.area := ⟨by rw [data.area_total]; exact ENNReal.ofReal_lt_top⟩
  have hT (i : Fin data.n) : Integrable (T i) data.area :=
    (integrable_const _).indicator (data.image_measurable i)
  have hEq : (fun z => gaussJacobian C D z) =ᵐ[parameterArea] fun z => ∑ i, S i z := by
    filter_upwards [data.source_coverage] with z hz
    by_cases hmem : ∃ i, z ∈ data.source i
    · obtain ⟨i, hi⟩ := hmem
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · dsimp only [S]
        rw [Set.indicator_of_mem hi]
        exact data.signed_jacobian i z hi
      · intro j _ hj
        exact Set.indicator_of_notMem (fun hj' =>
          Set.disjoint_left.mp (data.source_disjoint hj) hj' hi) _
    · have hZero : gaussJacobian C D z = 0 := by
        by_contra hn
        exact hmem (hz hn)
      simp [S, hZero, not_exists.mp hmem]
  have hLocal (i : Fin data.n) : (∫ z, S i z ∂parameterArea) = ∫ y, T i y ∂data.area := by
    dsimp only [S, T]
    rw [integral_indicator (data.source_measurable i), integral_const_mul, absolute_area data hJ,
      integral_indicator_const _ (data.image_measurable i), smul_eq_mul, mul_comm]
  have hCast (y : Space) : (sheetCount data.image data.sign y : ℝ) = ∑ i, T i y := by
    unfold sheetCount
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : y ∈ data.image i <;> simp [T, Set.indicator, hi]
  calc
    _ = ∫ z, ∑ i, S i z ∂parameterArea := integral_congr_ae hEq
    _ = ∑ i, ∫ z, S i z ∂parameterArea := integral_finsetSum _ (fun i _ => hS i)
    _ = ∑ i, ∫ y, T i y ∂data.area := Finset.sum_congr rfl fun i _ => hLocal i
    _ = ∫ y, ∑ i, T i y ∂data.area := (integral_finsetSum _ (fun i _ => hT i)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun y => (hCast y).symm)

/-- The Gauss integral is the signed count of the specified regular fiber, given verified
sheet-wise change of variables and the a.e. signed-count hypothesis. -/
theorem gaussLinking_eq_degree {C D : Core} {δ : ℝ} (h : Separated C D δ)
    (data : GaussDegreeData C D) :
    gaussLinking C D = (data.degree : ℝ) := by
  rw [gaussLinking_eq_integral_jacobian, jacobian_integral_as_count h data]
  have hEq : (fun y => (sheetCount data.image data.sign y : ℝ)) =ᵐ[data.area]
      (fun _ => (data.degree : ℝ)) :=
    data.count_constant.mono fun _ hy => congrArg (fun z : ℤ => (z : ℝ)) hy
  rw [integral_congr_ae hEq, integral_const, smul_eq_mul, measureReal_def, data.area_total,
    ENNReal.toReal_ofReal (by positivity), mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- On each certified sheet the regular fiber contains exactly one point if the
regular value belongs to that sheet's image. -/
theorem GaussDegreeData.regular_fiber_unique_on_sheet {C D : Core} (data : GaussDegreeData C D)
    {i : Fin data.n} (hi : data.regularValue ∈ data.image i) :
    ∃! q, q ∈ data.source i ∧ gaussMap C D q = data.regularValue := by
  obtain ⟨q, hq, hf⟩ := (data.bijective i).surjOn hi
  exact ⟨q, ⟨hq, hf⟩, fun x hx => (data.bijective i).injOn hx.1 hq (hx.2.trans hf.symm)⟩

/-- The labels counted by the degree enumerate the actual regular fiber. -/
def GaussDegreeData.regularFiberEquiv {C D : Core} (data : GaussDegreeData C D) :
    {i : Fin data.n // data.regularValue ∈ data.image i} ≃
      {q : Parameters // q ∈ parameterSquare ∧ gaussMap C D q = data.regularValue} := by
  classical
  let preimage (i : {i : Fin data.n // data.regularValue ∈ data.image i}) :=
    ((data.regular_fiber_unique_on_sheet i.property).exists).choose
  have hPreimage (i : {i : Fin data.n // data.regularValue ∈ data.image i}) :
      preimage i ∈ data.source i.val ∧ gaussMap C D (preimage i) = data.regularValue :=
    ((data.regular_fiber_unique_on_sheet i.property).exists).choose_spec
  let f (i : {i : Fin data.n // data.regularValue ∈ data.image i}) :
      {q : Parameters // q ∈ parameterSquare ∧ gaussMap C D q = data.regularValue} :=
    ⟨preimage i, data.source_inside _ (hPreimage i).1, (hPreimage i).2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    apply Subtype.ext
    by_contra hne
    have hPoint : preimage i = preimage j := congrArg Subtype.val hij
    have hj : preimage i ∈ data.source j.val := by rw [hPoint]; exact (hPreimage j).1
    exact Set.disjoint_left.mp (data.source_disjoint hne) (hPreimage i).1 hj
  · intro q
    obtain ⟨i, hi⟩ := (data.regular_fiber q.val q.property.1 q.property.2).2.2
    have hImage : data.regularValue ∈ data.image i := q.property.2 ▸ (data.bijective i).mapsTo hi
    let idx : {i : Fin data.n // data.regularValue ∈ data.image i} := ⟨i, hImage⟩
    refine ⟨idx, Subtype.ext ?_⟩
    exact (data.bijective i).injOn (hPreimage idx).1 hi ((hPreimage idx).2.trans q.property.2.symm)

theorem GaussDegreeData.finite_regular_fiber {C D : Core} (data : GaussDegreeData C D) :
    Finite {q : Parameters // q ∈ parameterSquare ∧ gaussMap C D q = data.regularValue} :=
  Finite.of_equiv _ data.regularFiberEquiv

/-- T011 uses the degree computed from the regular fiber instead of a supplied integral equality. -/
theorem tendsto_mutualHelicity_of_degree {u v : ℝ → Velocity}
    {region : Set Helicity.Coordinates} {t : ℝ} {T U : Tube} {P Q : Profile}
    {Γ₁ Γ₂ δ : ℝ} (h : Separated T.core U.core δ) (data : GaussDegreeData T.core U.core)
    (hPair : ∀ᶠ ε in 𝓝[>] 0, PairRealization (u ε) (v ε) region t T U P Q Γ₁ Γ₂ ε) :
    Tendsto (fun ε => mixedHelicity (u ε) (v ε) region t + mixedHelicity (v ε) (u ε) region t)
      (𝓝[>] 0) (𝓝 (linkageTerm Γ₁ Γ₂ data.degree)) :=
  tendsto_mutualHelicity_of_linkingNumber h hPair (gaussLinking_eq_degree h data)

/-- T009 supplies the two conserved circulation strengths when the two endpoint
Gauss maps have the same certified degree. -/
theorem material_linkageTerm_of_same_degree {u : Velocity} {p : Helicity.ScalarField}
    {γ₁ γ₂ : ℝ × ℝ → Space} {times labels₁ labels₂ : Set ℝ} {domain : Set Space}
    {a₁ b₁ a₂ b₂ t₀ t₁ δ₀ δ₁ : ℝ} {C₀ D₀ C₁ D₁ : Core}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hLoop₁ : SmoothMaterialLoop u γ₁ times domain labels₁ a₁ b₁)
    (hLoop₂ : SmoothMaterialLoop u γ₂ times domain labels₂ a₂ b₂)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times)
    (hSep₀ : Separated C₀ D₀ δ₀) (hSep₁ : Separated C₁ D₁ δ₁)
    (data₀ : GaussDegreeData C₀ D₀) (data₁ : GaussDegreeData C₁ D₁)
    (hDegree : data₁.degree = data₀.degree) :
    linkageTerm (circulationAlong (fun x => u (t₁, x)) (fun s => γ₁ (t₁, s)) a₁ b₁)
        (circulationAlong (fun x => u (t₁, x)) (fun s => γ₂ (t₁, s)) a₂ b₂)
          (gaussLinking C₁ D₁) =
      linkageTerm (circulationAlong (fun x => u (t₀, x)) (fun s => γ₁ (t₀, s)) a₁ b₁)
        (circulationAlong (fun x => u (t₀, x)) (fun s => γ₂ (t₀, s)) a₂ b₂)
          (gaussLinking C₀ D₀) := by
  apply linkageTerm_of_material_loops hTimes hConnected hEuler hLoop₁ hLoop₂ ht₀ ht₁
  rw [gaussLinking_eq_degree hSep₁ data₁, gaussLinking_eq_degree hSep₀ data₀, hDegree]

/-- For nonzero conserved strengths and unchanged self-helicity limits, T010 implies equality
of the two certified degrees when both total helicity limits have the T011 form. -/
theorem degree_eq_of_euler_limits {u : ℝ → Velocity} {p : ℝ → Helicity.ScalarField}
    {times : Set ℝ} {domain : Set Space} {region : Set Helicity.Coordinates}
    {t₀ t₁ S₁ S₂ Γ₁ Γ₂ δ₀ δ₁ : ℝ} {C₀ D₀ C₁ D₁ : Core}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, Helicity.fromCoordinates x ∈ domain)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times)
    (hSep₀ : Separated C₀ D₀ δ₀) (hSep₁ : Separated C₁ D₁ δ₁)
    (data₀ : GaussDegreeData C₀ D₀) (data₁ : GaussDegreeData C₁ D₁)
    (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hEuler : ∀ᶠ ε in 𝓝[>] 0, IncompressibleEulerOn (u ε) (p ε) times domain ∧
      ContDiffOn ℝ 2 (u ε) (times ×ˢ domain) ∧ ContDiffOn ℝ 2 (p ε) (times ×ˢ domain) ∧
      ∀ t ∈ times, (∫ x in region, Helicity.div (Helicity.flux (u ε) (p ε))
        (t, Helicity.fromCoordinates x)) = 0)
    (hLimit₀ : Tendsto (fun ε => Helicity.total (u ε) region t₀) (𝓝[>] 0)
      (𝓝 (S₁ + S₂ + linkageTerm Γ₁ Γ₂ (gaussLinking C₀ D₀))))
    (hLimit₁ : Tendsto (fun ε => Helicity.total (u ε) region t₁) (𝓝[>] 0)
      (𝓝 (S₁ + S₂ + linkageTerm Γ₁ Γ₂ (gaussLinking C₁ D₁)))) :
    data₁.degree = data₀.degree := by
  have hTotal := totalHelicity_limits_eq_of_euler hTimes hConnected hRegion hInside ht₀ ht₁
    hEuler hLimit₀ hLimit₁
  rw [gaussLinking_eq_degree hSep₀ data₀, gaussLinking_eq_degree hSep₁ data₁] at hTotal
  have hCoeff : 2 * Γ₁ * Γ₂ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hΓ₁) hΓ₂
  have hReal : (data₁.degree : ℝ) = (data₀.degree : ℝ) :=
    mul_left_cancel₀ hCoeff (add_left_cancel hTotal)
  exact_mod_cast hReal

end
end SST.ThinTube
