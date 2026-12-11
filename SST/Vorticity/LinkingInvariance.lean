import SST.Vorticity.GaussDegree
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace SST.ThinTube

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Topology

noncomputable section

private abbrev BoxCoordinates := Fin 3 → ℝ
private abbrev Components := Fin 3 → ℝ

private def triple (a b c : Components) : ℝ := a ⬝ᵥ (b ⨯₃ c)

private def coordinatePartial (F : BoxCoordinates → Space) (i : Fin 3) (x : BoxCoordinates) : Space :=
  fderiv ℝ F x (Pi.single i 1)

private theorem partial_smooth {F : BoxCoordinates → Space} {x : BoxCoordinates}
    (hF : ContDiffAt ℝ 2 F x) (i : Fin 3) : ContDiffAt ℝ 1 (coordinatePartial F i) x :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem partial_commute {F : BoxCoordinates → Space} {x : BoxCoordinates}
    (hF : ContDiffAt ℝ 2 F x) (i j : Fin 3) :
    coordinatePartial (coordinatePartial F j) i x = coordinatePartial (coordinatePartial F i) j x := by
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h (k : Fin 3) : HasFDerivAt (coordinatePartial F k)
      ((fderiv ℝ (fderiv ℝ F) x).flip (Pi.single k 1)) x := by
    change HasFDerivAt (fun y => (fderiv ℝ F y) (Pi.single k 1)) _ x
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k (1 : ℝ)) x)
  change fderiv ℝ (coordinatePartial F j) x (Pi.single i 1) =
    fderiv ℝ (coordinatePartial F i) x (Pi.single j 1)
  rw [(h j).fderiv, (h i).fderiv]
  exact hF.isSymmSndFDerivAt (by simp) _ _

private theorem dot_triple_identity (g a b c : Components) :
    (g ⬝ᵥ g) * triple a b c =
      (g ⬝ᵥ a) * triple g b c + (g ⬝ᵥ b) * triple a g c + (g ⬝ᵥ c) * triple a b g := by
  simp only [triple, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  ring

private theorem triple_smooth {F A B : BoxCoordinates → Space} {x : BoxCoordinates}
    (hF : ContDiffAt ℝ 1 F x) (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x) :
    ContDiffAt ℝ 1 (fun y => triple (F y).ofLp (A y).ofLp (B y).ofLp) x := by
  have comp (G : BoxCoordinates → Space) (hG : ContDiffAt ℝ 1 G x) (i : Fin 3) :
      ContDiffAt ℝ 1 (fun y => G y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hG
  simp only [triple, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  fun_prop (discharger := assumption)

private theorem triple_partial {F A B : BoxCoordinates → Space} {x : BoxCoordinates}
    (hF : DifferentiableAt ℝ F x) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (i : Fin 3) :
    fderiv ℝ (fun y => triple (F y).ofLp (A y).ofLp (B y).ofLp) x (Pi.single i 1) =
      triple (coordinatePartial F i x).ofLp (A x).ofLp (B x).ofLp +
      triple (F x).ofLp (coordinatePartial A i x).ofLp (B x).ofLp +
      triple (F x).ofLp (A x).ofLp (coordinatePartial B i x).ofLp := by
  have comp (G : BoxCoordinates → Space) (hG : DifferentiableAt ℝ G x) (j : Fin 3) :
      HasFDerivAt (fun y => G y j) ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘L fderiv ℝ G x) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hG.hasFDerivAt
  have hfDiff (j : Fin 3) := (comp F hF j).fderiv
  have haDiff (j : Fin 3) := (comp A hA j).fderiv
  have hbDiff (j : Fin 3) := (comp B hB j).fderiv
  have hdf (j : Fin 3) := (comp F hF j).differentiableAt
  have hda (j : Fin 3) := (comp A hA j).differentiableAt
  have hdb (j : Fin 3) := (comp B hB j).differentiableAt
  have hproj (j : Fin 3) (v : Space) : EuclideanSpace.proj j v = v.ofLp j := rfl
  simp only [triple, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  simp (disch := fun_prop (discharger := assumption)) only [fderiv_fun_add, fderiv_fun_sub,
    fderiv_fun_mul, add_apply, sub_apply, smul_apply, smul_eq_mul, hfDiff, haDiff, hbDiff,
    ContinuousLinearMap.comp_apply, coordinatePartial, hproj]
  ring

private def areaFlux (G : BoxCoordinates → Space) (i : Fin 3) (x : BoxCoordinates) : ℝ :=
  ![triple (G x).ofLp (coordinatePartial G 1 x).ofLp (coordinatePartial G 2 x).ofLp,
    triple (G x).ofLp (coordinatePartial G 2 x).ofLp (coordinatePartial G 0 x).ofLp,
    triple (G x).ofLp (coordinatePartial G 0 x).ofLp (coordinatePartial G 1 x).ofLp] i

private theorem areaFlux_smooth {G : BoxCoordinates → Space} {x : BoxCoordinates}
    (hG : ContDiffAt ℝ 2 G x) (i : Fin 3) : ContDiffAt ℝ 1 (areaFlux G i) x := by
  fin_cases i <;>
    exact triple_smooth (hG.of_le (by norm_num)) (partial_smooth hG _) (partial_smooth hG _)

private theorem areaFlux_div_zero {G : BoxCoordinates → Space} {x : BoxCoordinates}
    (hG : ContDiffAt ℝ 2 G x) (hUnit : (fun y => ‖G y‖) =ᶠ[𝓝 x] fun _ => 1) :
    ∑ i : Fin 3, fderiv ℝ (areaFlux G i) x (Pi.single i 1) = 0 := by
  have hd := hG.differentiableAt (by norm_num)
  have hdp (i : Fin 3) := (partial_smooth hG i).differentiableAt one_ne_zero
  have hnorm : ‖G x‖ = 1 := hUnit.self_of_nhds
  have hGG : (G x).ofLp ⬝ᵥ (G x).ofLp = 1 := by
    have h := real_inner_self_eq_norm_sq (G x)
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hnorm, one_pow] using h
  have hTan (i : Fin 3) : (G x).ofLp ⬝ᵥ (coordinatePartial G i x).ofLp = 0 := by
    have hsq : (fun y => ‖G y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      hUnit.mono fun y hy => by change ‖G y‖ = 1 at hy; change ‖G y‖ ^ 2 = 1; rw [hy, one_pow]
    have h := hd.hasFDerivAt.norm_sq.fderiv
    rw [hsq.fderiv_eq, fderiv_const_apply] at h
    have hApplied := congrArg (fun L : BoxCoordinates →L[ℝ] ℝ => L (Pi.single i 1)) h
    simp only [zero_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply] at hApplied
    change 0 = ⟪G x, coordinatePartial G i x⟫_ℝ + ⟪G x, coordinatePartial G i x⟫_ℝ at hApplied
    have hInner : ⟪G x, coordinatePartial G i x⟫_ℝ = 0 := by linarith
    rw [real_inner_comm] at hInner
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hInner
  have hTriple : triple (coordinatePartial G 0 x).ofLp (coordinatePartial G 1 x).ofLp (coordinatePartial G 2 x).ofLp = 0 := by
    simpa only [hGG, hTan, one_mul, zero_mul, add_zero] using
      dot_triple_identity (G x).ofLp (coordinatePartial G 0 x).ofLp (coordinatePartial G 1 x).ofLp (coordinatePartial G 2 x).ofLp
  rw [Fin.sum_univ_three]
  change fderiv ℝ (fun y => triple (G y).ofLp (coordinatePartial G 1 y).ofLp (coordinatePartial G 2 y).ofLp) x
      (Pi.single 0 1) +
    fderiv ℝ (fun y => triple (G y).ofLp (coordinatePartial G 2 y).ofLp (coordinatePartial G 0 y).ofLp) x
      (Pi.single 1 1) +
    fderiv ℝ (fun y => triple (G y).ofLp (coordinatePartial G 0 y).ofLp (coordinatePartial G 1 y).ofLp) x
      (Pi.single 2 1) = 0
  rw [triple_partial hd (hdp 1) (hdp 2), triple_partial hd (hdp 2) (hdp 0),
    triple_partial hd (hdp 0) (hdp 1), partial_commute hG 1 0, partial_commute hG 2 0,
    partial_commute hG 2 1]
  have cycles (a b c : Components) : triple b c a = triple a b c := by
    simp only [triple, cross_apply, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
    ring
  rw [cycles (coordinatePartial G 0 x).ofLp (coordinatePartial G 1 x).ofLp (coordinatePartial G 2 x).ofLp,
    ← cycles (coordinatePartial G 2 x).ofLp (coordinatePartial G 0 x).ofLp (coordinatePartial G 1 x).ofLp,
    hTriple]
  simp only [triple, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  ring

private def timeFace (G : BoxCoordinates → Space) (t : ℝ) : ℝ :=
  ∫ z : Parameters, areaFlux G 0 ![t, z.1, z.2] ∂parameterArea

private theorem timeFace_eq_faceIntegral (G : BoxCoordinates → Space) (a b t : ℝ) :
    (∫ y in Icc (![a, 0, 0] ∘ (0 : Fin 3).succAbove) (![b, 1, 1] ∘ (0 : Fin 3).succAbove),
      areaFlux G 0 ((0 : Fin 3).insertNth t y)) = timeFace G t := by
  have hl : (![a, 0, 0] : BoxCoordinates) ∘ (0 : Fin 3).succAbove = 0 := by
    funext j
    fin_cases j <;> rfl
  have hu : (![b, 1, 1] : BoxCoordinates) ∘ (0 : Fin 3).succAbove = 1 := by
    funext j
    fin_cases j <;> rfl
  rw [hl, hu]
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hμ : MeasurePreserving e ((volume : Measure (Fin 2 → ℝ)).restrict (Icc 0 1))
      parameterArea := by
    rw [parameterArea, parameterMeasure, Measure.prod_restrict]
    have hpre : e ⁻¹' (parameterInterval ×ˢ parameterInterval) = Icc 0 1 := by
      ext y
      change (y 0 ∈ parameterInterval ∧ y 1 ∈ parameterInterval) ↔
        ((∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1))
      simp only [parameterInterval, mem_Icc, Fin.forall_fin_two]
      tauto
    rw [← hpre]
    exact (volume_preserving_piFinTwo (fun _ => ℝ)).restrict_preimage_emb
      e.measurableEmbedding _
  rw [timeFace, ← hμ.integral_comp e.measurableEmbedding]
  congr 1
  funext y
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Cartesian Stokes argument for the sphere area form pulled back to a box. -/
private theorem timeFace_eq_of_matching_sides {G : BoxCoordinates → Space} {a b : ℝ}
    (hab : a ≤ b)
    (hG : ∀ x ∈ Icc (![a, 0, 0] : BoxCoordinates) ![b, 1, 1], ContDiffAt ℝ 2 G x)
    (hUnit : ∀ x ∈ Icc (![a, 0, 0] : BoxCoordinates) ![b, 1, 1],
      (fun y => ‖G y‖) =ᶠ[𝓝 x] fun _ => 1)
    (hSides : ∀ i : Fin 3, i ≠ 0 → ∀ y ∈ Icc (![a, 0, 0] ∘ i.succAbove)
        (![b, 1, 1] ∘ i.succAbove), areaFlux G i (i.insertNth 1 y) = areaFlux G i (i.insertNth 0 y)) :
    timeFace G b = timeFace G a := by
  let lo : BoxCoordinates := ![a, 0, 0]
  let hi : BoxCoordinates := ![b, 1, 1]
  have hle : lo ≤ hi := by
    intro i
    fin_cases i <;> first | exact hab | exact zero_le_one
  have hCont (i : Fin 3) : ContinuousOn (areaFlux G i) (Icc lo hi) := fun x hx =>
    (areaFlux_smooth (hG x hx) i).continuousAt.continuousWithinAt
  have hDeriv (x : BoxCoordinates) (hx : x ∈ Icc lo hi) (i : Fin 3) :
      HasFDerivAt (areaFlux G i) (fderiv ℝ (areaFlux G i) x) x :=
    ((areaFlux_smooth (hG x hx) i).differentiableAt one_ne_zero).hasFDerivAt
  have hZero : EqOn (fun x => ∑ i : Fin 3, fderiv ℝ (areaFlux G i) x (Pi.single i 1))
      (fun _ => 0) (Icc lo hi) := fun x hx => areaFlux_div_zero (hG x hx) (hUnit x hx)
  have hInt : IntegrableOn (fun x => ∑ i : Fin 3, fderiv ℝ (areaFlux G i) x (Pi.single i 1))
      (Icc lo hi) :=
    (integrableOn_congr_fun hZero measurableSet_Icc).mpr (integrableOn_zero)
  have h := integral_divergence_of_hasFDerivAt_off_countable' lo hi hle (areaFlux G)
    (fun i x => fderiv ℝ (areaFlux G i) x) ∅ countable_empty hCont
      (fun x hx i => hDeriv x
        ⟨fun j => (hx.1 j trivial).1.le, fun j => (hx.1 j trivial).2.le⟩ i) hInt
  rw [setIntegral_congr_fun measurableSet_Icc hZero, integral_zero] at h
  rw [Finset.sum_eq_single (0 : Fin 3)] at h
  · have hLo : lo 0 = a := rfl
    have hHi : hi 0 = b := rfl
    rw [hLo, hHi] at h
    change 0 = (∫ y in Icc (![a, 0, 0] ∘ (0 : Fin 3).succAbove)
      (![b, 1, 1] ∘ (0 : Fin 3).succAbove), areaFlux G 0 ((0 : Fin 3).insertNth b y)) -
      (∫ y in Icc (![a, 0, 0] ∘ (0 : Fin 3).succAbove)
      (![b, 1, 1] ∘ (0 : Fin 3).succAbove), areaFlux G 0 ((0 : Fin 3).insertNth a y)) at h
    rw [timeFace_eq_faceIntegral G a b b, timeFace_eq_faceIntegral G a b a] at h
    exact sub_eq_zero.mp h.symm
  · intro i _ hi0
    have hLo : lo i = 0 := by fin_cases i <;> first | contradiction | rfl
    have hHi : hi i = 1 := by fin_cases i <;> first | contradiction | rfl
    rw [hLo, hHi, setIntegral_congr_fun measurableSet_Icc (hSides i hi0), sub_self]
  · simp

/-- The moving position evaluated at a time and an oriented loop label. -/
def coreMotion (C : ℝ → Core) (q : ℝ × ℝ) : Space := (C q.1).position q.2

/-- The two centerline traces remain disjoint at each time in the set. -/
def DisjointCoreMotion (C D : ℝ → Core) (times : Set ℝ) : Prop :=
  ∀ t ∈ times, Disjoint ((C t).position '' parameterInterval) ((D t).position '' parameterInterval)

private def movingDifference (C D : ℝ → Core) (q : BoxCoordinates) : Space :=
  (D (q 0)).position (q 2) - (C (q 0)).position (q 1)

private def movingGaussMap (C D : ℝ → Core) (q : BoxCoordinates) : Space :=
  gaussMap (C (q 0)) (D (q 0)) (q 1, q 2)

private theorem movingGaussMap_eq (C D : ℝ → Core) (q : BoxCoordinates) :
    movingGaussMap C D q = ‖movingDifference C D q‖⁻¹ • movingDifference C D q := rfl

private theorem movingGaussMap_smooth {C D : ℝ → Core} {times labels₁ labels₂ : Set ℝ}
    (hTimes : IsOpen times) (hLabels₁ : IsOpen labels₁) (hLabels₂ : IsOpen labels₂)
    (hC : ContDiffOn ℝ 2 (coreMotion C) (times ×ˢ labels₁))
    (hD : ContDiffOn ℝ 2 (coreMotion D) (times ×ˢ labels₂))
    (hDisjoint : DisjointCoreMotion C D times) {x : BoxCoordinates}
    (ht : x 0 ∈ times) (hs : x 1 ∈ parameterInterval) (hr : x 2 ∈ parameterInterval)
    (hs' : x 1 ∈ labels₁) (hr' : x 2 ∈ labels₂) :
    ContDiffAt ℝ 2 (movingGaussMap C D) x ∧
      (fun y => ‖movingGaussMap C D y‖) =ᶠ[𝓝 x] fun _ => 1 := by
  have hCAt := hC.contDiffAt ((hTimes.prod hLabels₁).mem_nhds (show (x 0, x 1) ∈ _ from ⟨ht, hs'⟩))
  have hDAt := hD.contDiffAt ((hTimes.prod hLabels₂).mem_nhds (show (x 0, x 2) ∈ _ from ⟨ht, hr'⟩))
  have hp (i : Fin 3) : ContDiffAt ℝ 2 (fun (q : BoxCoordinates) => (q 0, q i)) x :=
    ((contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk (contDiff_apply ℝ ℝ i)).contDiffAt
  have hd : ContDiffAt ℝ 2 (movingDifference C D) x :=
    (hDAt.comp x (hp 2)).sub (hCAt.comp x (hp 1))
  have hne : movingDifference C D x ≠ 0 := by
    intro heq
    have hPos : (D (x 0)).position (x 2) = (C (x 0)).position (x 1) := sub_eq_zero.mp heq
    exact Set.disjoint_left.mp (hDisjoint (x 0) ht) (mem_image_of_mem _ hs)
      (hPos ▸ mem_image_of_mem (D (x 0)).position hr)
  have hNear := hd.continuousAt.eventually_ne hne
  refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ 2 (fun y => ‖movingDifference C D y‖⁻¹ • movingDifference C D y) x
    exact ((hd.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hd
  · filter_upwards [hNear] with y hy
    have hn := norm_ne_zero_iff.mpr hy
    change ‖movingGaussMap C D y‖ = 1
    simp [movingGaussMap_eq, norm_smul, hn]

private theorem hasDerivAt_timeLine (t s r : ℝ) :
    HasDerivAt (fun z => (![z, s, r] : BoxCoordinates)) (Pi.single 0 1) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;>
    first | exact hasDerivAt_id' t | simpa [Pi.single_apply] using hasDerivAt_const t _

private theorem hasDerivAt_firstLine (t s r : ℝ) :
    HasDerivAt (fun z => (![t, z, r] : BoxCoordinates)) (Pi.single 1 1) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;>
    first | exact hasDerivAt_id' s | simpa [Pi.single_apply] using hasDerivAt_const s _

private theorem hasDerivAt_secondLine (t s r : ℝ) :
    HasDerivAt (fun z => (![t, s, z] : BoxCoordinates)) (Pi.single 2 1) r := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;>
    first | exact hasDerivAt_id' r | simpa [Pi.single_apply] using hasDerivAt_const r _

private theorem coordinatePartial_eq_deriv {G : BoxCoordinates → Space} {line : ℝ → BoxCoordinates}
    {z : ℝ} {i : Fin 3} (h : DifferentiableAt ℝ G (line z))
    (hLine : HasDerivAt line (Pi.single i 1) z) :
    coordinatePartial G i (line z) = deriv (fun w => G (line w)) z :=
  (h.hasFDerivAt.comp_hasDerivAt z hLine).deriv.symm

private theorem areaFlux_first_seam {C D : ℝ → Core} {t r : ℝ}
    (h0 : DifferentiableAt ℝ (movingGaussMap C D) ![t, 0, r])
    (h1 : DifferentiableAt ℝ (movingGaussMap C D) ![t, 1, r]) :
    areaFlux (movingGaussMap C D) 1 ![t, 1, r] = areaFlux (movingGaussMap C D) 1 ![t, 0, r] := by
  have seam (x y : ℝ) : movingGaussMap C D ![x, 0, y] = movingGaussMap C D ![x, 1, y] :=
    (gaussMap_identifies_edges (C x) (D x)).1 y
  change triple (movingGaussMap C D ![t, 1, r]).ofLp
    (coordinatePartial (movingGaussMap C D) 2 ![t, 1, r]).ofLp
    (coordinatePartial (movingGaussMap C D) 0 ![t, 1, r]).ofLp =
    triple (movingGaussMap C D ![t, 0, r]).ofLp
    (coordinatePartial (movingGaussMap C D) 2 ![t, 0, r]).ofLp
    (coordinatePartial (movingGaussMap C D) 0 ![t, 0, r]).ofLp
  rw [← seam t r, coordinatePartial_eq_deriv h1 (hasDerivAt_secondLine t 1 r),
    coordinatePartial_eq_deriv h0 (hasDerivAt_secondLine t 0 r),
    coordinatePartial_eq_deriv h1 (hasDerivAt_timeLine t 1 r),
    coordinatePartial_eq_deriv h0 (hasDerivAt_timeLine t 0 r),
    ← funext (fun z => seam t z), ← funext (fun z => seam z r)]

private theorem areaFlux_second_seam {C D : ℝ → Core} {t s : ℝ}
    (h0 : DifferentiableAt ℝ (movingGaussMap C D) ![t, s, 0])
    (h1 : DifferentiableAt ℝ (movingGaussMap C D) ![t, s, 1]) :
    areaFlux (movingGaussMap C D) 2 ![t, s, 1] = areaFlux (movingGaussMap C D) 2 ![t, s, 0] := by
  have seam (x y : ℝ) : movingGaussMap C D ![x, y, 0] = movingGaussMap C D ![x, y, 1] :=
    (gaussMap_identifies_edges (C x) (D x)).2 y
  change triple (movingGaussMap C D ![t, s, 1]).ofLp
    (coordinatePartial (movingGaussMap C D) 0 ![t, s, 1]).ofLp
    (coordinatePartial (movingGaussMap C D) 1 ![t, s, 1]).ofLp =
    triple (movingGaussMap C D ![t, s, 0]).ofLp
    (coordinatePartial (movingGaussMap C D) 0 ![t, s, 0]).ofLp
    (coordinatePartial (movingGaussMap C D) 1 ![t, s, 0]).ofLp
  rw [← seam t s, coordinatePartial_eq_deriv h1 (hasDerivAt_timeLine t s 1),
    coordinatePartial_eq_deriv h0 (hasDerivAt_timeLine t s 0),
    coordinatePartial_eq_deriv h1 (hasDerivAt_firstLine t s 1),
    coordinatePartial_eq_deriv h0 (hasDerivAt_firstLine t s 0),
    ← funext (fun z => seam z s), ← funext (fun z => seam t z)]

private theorem timeFace_eq_gaussJacobian {C D : ℝ → Core} {t : ℝ}
    {δ : ℝ} (hSep : Separated (C t) (D t) δ)
    (hSmooth : ∀ z ∈ parameterSquare, DifferentiableAt ℝ (movingGaussMap C D) ![t, z.1, z.2]) :
    timeFace (movingGaussMap C D) t = ∫ z, gaussJacobian (C t) (D t) z ∂parameterArea := by
  apply integral_congr_ae
  filter_upwards [ae_parameterSquare] with z hz
  rw [gaussJacobian_eq_derivatives hSep hz.1 hz.2]
  change triple (movingGaussMap C D ![t, z.1, z.2]).ofLp
    (coordinatePartial (movingGaussMap C D) 1 ![t, z.1, z.2]).ofLp
    (coordinatePartial (movingGaussMap C D) 2 ![t, z.1, z.2]).ofLp = _
  rw [coordinatePartial_eq_deriv (hSmooth z hz) (hasDerivAt_firstLine t z.1 z.2),
    coordinatePartial_eq_deriv (hSmooth z hz) (hasDerivAt_secondLine t z.1 z.2)]
  rfl

private theorem gaussLinking_eq_of_ordered_deformation {C D : ℝ → Core}
    {times labels₁ labels₂ : Set ℝ} {a b : ℝ}
    (hTimes : IsOpen times) (hLabels₁ : IsOpen labels₁) (hLabels₂ : IsOpen labels₂)
    (hI₁ : parameterInterval ⊆ labels₁) (hI₂ : parameterInterval ⊆ labels₂)
    (hC : ContDiffOn ℝ 2 (coreMotion C) (times ×ˢ labels₁))
    (hD : ContDiffOn ℝ 2 (coreMotion D) (times ×ˢ labels₂))
    (hDisjoint : DisjointCoreMotion C D times) (hab : a ≤ b) (hSpan : Icc a b ⊆ times) :
    gaussLinking (C b) (D b) = gaussLinking (C a) (D a) := by
  have hSmooth (x : BoxCoordinates) (ht : x 0 ∈ times)
      (hs : x 1 ∈ parameterInterval) (hr : x 2 ∈ parameterInterval) :=
    movingGaussMap_smooth hTimes hLabels₁ hLabels₂ hC hD hDisjoint ht hs hr (hI₁ hs) (hI₂ hr)
  let lo : BoxCoordinates := ![a, 0, 0]
  let hi : BoxCoordinates := ![b, 1, 1]
  have hBox (x : BoxCoordinates) (hx : x ∈ Icc lo hi) :=
    hSmooth x (hSpan ⟨hx.1 0, hx.2 0⟩) ⟨hx.1 1, hx.2 1⟩ ⟨hx.1 2, hx.2 2⟩
  have hSide (i : Fin 3) (hi0 : i ≠ 0) (y : Fin 2 → ℝ)
      (hy : y ∈ Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove)) :
      areaFlux (movingGaussMap C D) i (i.insertNth 1 y) =
        areaFlux (movingGaussMap C D) i (i.insertNth 0 y) := by
    have hLo : lo i = 0 := by fin_cases i <;> first | contradiction | rfl
    have hHi : hi i = 1 := by fin_cases i <;> first | contradiction | rfl
    have hSideDiff (z : ℝ) (hz : z ∈ parameterInterval) :
        DifferentiableAt ℝ (movingGaussMap C D) (i.insertNth z y) := by
      apply (hBox _ ⟨?_, ?_⟩).1.differentiableAt (by norm_num)
      · exact Fin.le_insertNth_iff.mpr ⟨by rw [hLo]; exact hz.1, hy.1⟩
      · exact Fin.insertNth_le_iff.mpr ⟨by rw [hHi]; exact hz.2, hy.2⟩
    have h0 := hSideDiff 0 (left_mem_Icc.mpr zero_le_one)
    have h1 := hSideDiff 1 (right_mem_Icc.mpr zero_le_one)
    fin_cases i
    · exact (hi0 rfl).elim
    · have hInsert (z : ℝ) : (1 : Fin 3).insertNth z y = ![y 0, z, y 1] := by
        ext j
        fin_cases j <;> rfl
      change DifferentiableAt ℝ (movingGaussMap C D) ((1 : Fin 3).insertNth 0 y) at h0
      change DifferentiableAt ℝ (movingGaussMap C D) ((1 : Fin 3).insertNth 1 y) at h1
      change areaFlux (movingGaussMap C D) 1 ((1 : Fin 3).insertNth 1 y) =
        areaFlux (movingGaussMap C D) 1 ((1 : Fin 3).insertNth 0 y)
      simp only [hInsert] at h0 h1 ⊢
      exact areaFlux_first_seam h0 h1
    · have hInsert (z : ℝ) : (2 : Fin 3).insertNth z y = ![y 0, y 1, z] := by
        ext j
        fin_cases j <;> rfl
      change DifferentiableAt ℝ (movingGaussMap C D) ((2 : Fin 3).insertNth 0 y) at h0
      change DifferentiableAt ℝ (movingGaussMap C D) ((2 : Fin 3).insertNth 1 y) at h1
      change areaFlux (movingGaussMap C D) 2 ((2 : Fin 3).insertNth 1 y) =
        areaFlux (movingGaussMap C D) 2 ((2 : Fin 3).insertNth 0 y)
      simp only [hInsert] at h0 h1 ⊢
      exact areaFlux_second_seam h0 h1
  have hFaces := timeFace_eq_of_matching_sides hab (fun x hx => (hBox x hx).1)
    (fun x hx => (hBox x hx).2) hSide
  have hFace (t : ℝ) (ht : t ∈ times) :
      timeFace (movingGaussMap C D) t = ∫ z, gaussJacobian (C t) (D t) z ∂parameterArea := by
    obtain ⟨δ, hSep⟩ := separated_of_disjoint (hDisjoint t ht)
    exact timeFace_eq_gaussJacobian hSep fun z hz =>
      (hSmooth ![t, z.1, z.2] ht hz.1 hz.2).1.differentiableAt (by norm_num)
  rw [hFace b (hSpan (right_mem_Icc.mpr hab)), hFace a (hSpan (left_mem_Icc.mpr hab))] at hFaces
  rw [gaussLinking_eq_integral_jacobian, gaussLinking_eq_integral_jacobian, hFaces]

/-- T013. A smooth deformation through disjoint closed oriented centerlines preserves
the Gauss linking integral. Closure cancels the paired faces of the parameter box. -/
theorem gaussLinking_eq_of_smooth_deformation {C D : ℝ → Core} {times labels₁ labels₂ : Set ℝ}
    {t₀ t₁ : ℝ} (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hLabels₁ : IsOpen labels₁) (hLabels₂ : IsOpen labels₂)
    (hI₁ : parameterInterval ⊆ labels₁) (hI₂ : parameterInterval ⊆ labels₂)
    (hC : ContDiffOn ℝ 2 (coreMotion C) (times ×ˢ labels₁))
    (hD : ContDiffOn ℝ 2 (coreMotion D) (times ×ˢ labels₂))
    (hDisjoint : DisjointCoreMotion C D times) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    gaussLinking (C t₁) (D t₁) = gaussLinking (C t₀) (D t₀) := by
  have hSpan {a b : ℝ} (ha : a ∈ times) (hb : b ∈ times) : Icc a b ⊆ times :=
    Icc_subset_uIcc.trans (hConnected.ordConnected.uIcc_subset ha hb)
  rcases le_total t₀ t₁ with h | h
  · exact gaussLinking_eq_of_ordered_deformation hTimes hLabels₁ hLabels₂ hI₁ hI₂ hC hD
      hDisjoint h (hSpan ht₀ ht₁)
  · exact (gaussLinking_eq_of_ordered_deformation hTimes hLabels₁ hLabels₂ hI₁ hI₂ hC hD
      hDisjoint h (hSpan ht₁ ht₀)).symm

/-- A pair of transported cores supplies the smooth deformation in T013. -/
theorem gaussLinking_eq_of_material_loops {u : Velocity} {C D : ℝ → Core}
    {times labels₁ labels₂ : Set ℝ} {domain : Set Space} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hC : SmoothMaterialLoop u (coreMotion C) times domain labels₁ 0 1)
    (hD : SmoothMaterialLoop u (coreMotion D) times domain labels₂ 0 1)
    (hDisjoint : DisjointCoreMotion C D times) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    gaussLinking (C t₁) (D t₁) = gaussLinking (C t₀) (D t₀) := by
  apply gaussLinking_eq_of_smooth_deformation hTimes hConnected hC.labels_open hD.labels_open
    _ _ hC.smooth hD.smooth hDisjoint ht₀ ht₁
  · simpa only [parameterInterval, uIcc_of_le zero_le_one] using hC.interval_subset
  · simpa only [parameterInterval, uIcc_of_le zero_le_one] using hD.interval_subset

/-- T012 transports any certified integer identification at the initial time. -/
theorem gaussLinking_eq_initial_degree_of_material_loops {u : Velocity} {C D : ℝ → Core}
    {times labels₁ labels₂ : Set ℝ} {domain : Set Space} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hC : SmoothMaterialLoop u (coreMotion C) times domain labels₁ 0 1)
    (hD : SmoothMaterialLoop u (coreMotion D) times domain labels₂ 0 1)
    (hDisjoint : DisjointCoreMotion C D times) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times)
    (data : GaussDegreeData (C t₀) (D t₀)) :
    gaussLinking (C t₁) (D t₁) = (data.degree : ℝ) := by
  obtain ⟨δ, hSep⟩ := separated_of_disjoint (hDisjoint t₀ ht₀)
  exact (gaussLinking_eq_of_material_loops hTimes hConnected hC hD hDisjoint ht₀ ht₁).trans
    (gaussLinking_eq_degree hSep data)

/-- With T012 data at both endpoints the signed regular-fiber degrees agree. -/
theorem degree_eq_of_material_loops {u : Velocity} {C D : ℝ → Core}
    {times labels₁ labels₂ : Set ℝ} {domain : Set Space} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hC : SmoothMaterialLoop u (coreMotion C) times domain labels₁ 0 1)
    (hD : SmoothMaterialLoop u (coreMotion D) times domain labels₂ 0 1)
    (hDisjoint : DisjointCoreMotion C D times) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times)
    (data₀ : GaussDegreeData (C t₀) (D t₀)) (data₁ : GaussDegreeData (C t₁) (D t₁)) :
    data₁.degree = data₀.degree := by
  obtain ⟨δ, hSep⟩ := separated_of_disjoint (hDisjoint t₁ ht₁)
  exact_mod_cast (gaussLinking_eq_degree hSep data₁).symm.trans
    (gaussLinking_eq_initial_degree_of_material_loops hTimes hConnected hC hD hDisjoint ht₀ ht₁ data₀)

/-- Circulation of the Euler velocity along the oriented moving core. -/
noncomputable def coreCirculation (u : Velocity) (C : ℝ → Core) (t : ℝ) : ℝ :=
  circulationAlong (fun x => u (t, x)) (C t).position 0 1

/-- T009 and T013 conserve the complete mutual term of T011. -/
theorem linkageTerm_eq_of_material_deformation {u : Velocity} {p : Helicity.ScalarField}
    {C D : ℝ → Core} {times labels₁ labels₂ : Set ℝ} {domain : Set Space} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hC : SmoothMaterialLoop u (coreMotion C) times domain labels₁ 0 1)
    (hD : SmoothMaterialLoop u (coreMotion D) times domain labels₂ 0 1)
    (hDisjoint : DisjointCoreMotion C D times) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    linkageTerm (coreCirculation u C t₁) (coreCirculation u D t₁) (gaussLinking (C t₁) (D t₁)) =
      linkageTerm (coreCirculation u C t₀) (coreCirculation u D t₀) (gaussLinking (C t₀) (D t₀)) := by
  have hLink := gaussLinking_eq_of_material_loops hTimes hConnected hC hD hDisjoint ht₀ ht₁
  simpa only [coreCirculation, coreMotion] using
    linkageTerm_of_material_loops hTimes hConnected hEuler hC hD ht₀ ht₁ hLink

/-- The two realized cross-helicity terms at the later time converge to the initial
material-loop linkage term. -/
theorem tendsto_mutualHelicity_of_material_deformation {u : Velocity} {p : Helicity.ScalarField}
    {v w : ℝ → Velocity} {region : Set Helicity.Coordinates} {T U : Tube} {P Q : Profile}
    {C D : ℝ → Core} {times labels₁ labels₂ : Set ℝ} {domain : Set Space} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hC : SmoothMaterialLoop u (coreMotion C) times domain labels₁ 0 1)
    (hD : SmoothMaterialLoop u (coreMotion D) times domain labels₂ 0 1)
    (hDisjoint : DisjointCoreMotion C D times) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times)
    (hT : T.core = C t₁) (hU : U.core = D t₁)
    (hPair : ∀ᶠ ε in 𝓝[>] 0, PairRealization (v ε) (w ε) region t₁ T U P Q
      (coreCirculation u C t₁) (coreCirculation u D t₁) ε) :
    Tendsto (fun ε => mixedHelicity (v ε) (w ε) region t₁ + mixedHelicity (w ε) (v ε) region t₁)
      (𝓝[>] 0)
      (𝓝 (linkageTerm (coreCirculation u C t₀) (coreCirculation u D t₀) (gaussLinking (C t₀) (D t₀)))) := by
  obtain ⟨δ, hSep⟩ := separated_of_disjoint (hDisjoint t₁ ht₁)
  have hSep' : Separated T.core U.core δ := by rw [hT, hU]; exact hSep
  have hLimit := tendsto_mutualHelicity hSep' hPair
  rwa [hT, hU, linkageTerm_eq_of_material_deformation hTimes hConnected hEuler hC hD hDisjoint ht₀ ht₁]
    at hLimit

end
end SST.ThinTube
