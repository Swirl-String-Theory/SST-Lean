import SST.FiniteCore.BiotSavartSimilarity
import SST.FiniteCore.BiotSavartCirculation

/-! T063 transports the closed oriented strand pair and compares its linking
with twist and writhe when the transported edge has a certified normal framing. -/

namespace SST.ThinTube

open Set
open scoped ContDiff

noncomputable section

/-- Push forward a closed oriented core and its label derivative by a spatial map. -/
def Core.pushForward (C : Core) (F : Space → Space) (hF : ContDiff ℝ 1 F) : Core where
  position := F ∘ C.position
  tangent := fun s => fderiv ℝ F (C.position s) (C.tangent s)
  continuous_position := hF.continuous.comp C.continuous_position
  continuous_tangent :=
    ((hF.continuous_fderiv (by simp)).comp C.continuous_position).clm_apply C.continuous_tangent
  hasDerivAt := fun s hs =>
    ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (C.hasDerivAt s hs)
  closed := congrArg F C.closed

private theorem Core.pushForward_eq_of_identity (C : Core) {F : Space → Space}
    (hF : ContDiff ℝ 1 F) (hId : ∀ x, F x = x) : C.pushForward F hF = C := by
  have h : F = id := funext hId
  subst F
  cases C
  simp [Core.pushForward]

/-- A jointly smooth motion given by injective spatial slices preserves the
Gauss linking of initially disjoint cores, with their original label orientation. -/
theorem gaussLinking_pushForward_eq (C D : Core) {X : ℝ × Space → Space}
    {times : Set ℝ} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hX : ContDiffOn ℝ 2 X (times ×ˢ univ))
    (hSlices : ∀ t, ContDiff ℝ 1 (fun x => X (t, x)))
    (hInj : ∀ t ∈ times, Function.Injective (fun x => X (t, x)))
    (hId : ∀ x, X (t₀, x) = x)
    (hC : ContDiff ℝ 2 C.position) (hD : ContDiff ℝ 2 D.position)
    (hDisjoint : Disjoint (C.position '' parameterInterval) (D.position '' parameterInterval))
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    gaussLinking (C.pushForward (fun x => X (t₁, x)) (hSlices t₁))
      (D.pushForward (fun x => X (t₁, x)) (hSlices t₁)) = gaussLinking C D := by
  let C' (t : ℝ) := C.pushForward (fun x => X (t, x)) (hSlices t)
  let D' (t : ℝ) := D.pushForward (fun x => X (t, x)) (hSlices t)
  have hsmooth (E : Core) (hE : ContDiff ℝ 2 E.position) :
      ContDiffOn ℝ 2 (coreMotion (fun t => E.pushForward (fun x => X (t, x)) (hSlices t)))
        (times ×ˢ (univ : Set ℝ)) :=
    hX.comp (contDiff_fst.prodMk (hE.comp contDiff_snd)).contDiffOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hSep : DisjointCoreMotion C' D' times := by
    intro t ht
    apply Set.disjoint_left.mpr
    rintro _ ⟨r, hr, rfl⟩ ⟨s, hs, he⟩
    exact Set.disjoint_left.mp hDisjoint ⟨r, hr, rfl⟩ ⟨s, hs, hInj t ht he⟩
  have hLink := gaussLinking_eq_of_smooth_deformation (C := C') (D := D')
    (labels₁ := univ) (labels₂ := univ) hTimes hConnected isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) (hsmooth C hC) (hsmooth D hD) hSep ht₀ ht₁
  have hC₀ : C' t₀ = C := C.pushForward_eq_of_identity (hSlices t₀) hId
  have hD₀ : D' t₀ = D := D.pushForward_eq_of_identity (hSlices t₀) hId
  rw [hC₀, hD₀] at hLink
  exact hLink

/-- The pointwise Cauchy law preserves the signed factor relating vorticity to
the tangent of a pushed-forward oriented strand. -/
theorem Core.pushForward_weightedTangent {C : Core} {F : Space → Space}
    (hF : ContDiff ℝ 1 F) {omega₀ omega₁ : Space → Space} {s k l : ℝ}
    (hCauchy : omega₁ (F (C.position s)) = fderiv ℝ F (C.position s) (omega₀ (C.position s)))
    (hTangent : k • C.tangent s = l • omega₀ (C.position s)) :
    k • (C.pushForward F hF).tangent s = l • omega₁ ((C.pushForward F hF).position s) := by
  change k • fderiv ℝ F (C.position s) (C.tangent s) = l • omega₁ (F (C.position s))
  rw [hCauchy, ← map_smul, hTangent, map_smul]

/-- For two normal ribbon descriptions of the same transported linking sector,
the change in twist is the negative change in writhe. The endpoint
Călugăreanu–White identities and the link of the actual transported edge are explicit. -/
theorem Ribbon.twist_change_eq_neg_writhe_change {R₀ R₁ : Ribbon} {w₀ w₁ : ℝ}
    (hLink : R₁.selfLinking w₁ = R₀.selfLinking w₀)
    (hCW₀ : R₀.selfLinking w₀ = writhe R₀.core + R₀.twist)
    (hCW₁ : R₁.selfLinking w₁ = writhe R₁.core + R₁.twist) :
    R₁.twist - R₀.twist = -(writhe R₁.core - writhe R₀.core) := by
  rw [hCW₀, hCW₁] at hLink
  linarith

/-- When a final normal ribbon realizes both advected curves, the T014 endpoint
identities convert the preserved material link to the twist–writhe exchange. -/
theorem Ribbon.twist_change_eq_of_pushForward {R₀ R₁ : Ribbon} {w₀ w₁ : ℝ}
    {X : ℝ × Space → Space} {times : Set ℝ} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hX : ContDiffOn ℝ 2 X (times ×ˢ univ))
    (hSlices : ∀ t, ContDiff ℝ 1 (fun x => X (t, x)))
    (hInj : ∀ t ∈ times, Function.Injective (fun x => X (t, x)))
    (hId : ∀ x, X (t₀, x) = x)
    (hC : ContDiff ℝ 2 R₀.core.position) (hD : ContDiff ℝ 2 (R₀.pushOff w₀).position)
    (hSep : Disjoint (R₀.core.position '' parameterInterval)
      ((R₀.pushOff w₀).position '' parameterInterval))
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times)
    (hCore : R₁.core = R₀.core.pushForward (fun x => X (t₁, x)) (hSlices t₁))
    (hEdge : R₁.pushOff w₁ = (R₀.pushOff w₀).pushForward (fun x => X (t₁, x)) (hSlices t₁))
    (hCW₀ : R₀.selfLinking w₀ = writhe R₀.core + R₀.twist)
    (hCW₁ : R₁.selfLinking w₁ = writhe R₁.core + R₁.twist) :
    R₁.twist - R₀.twist = -(writhe R₁.core - writhe R₀.core) := by
  apply Ribbon.twist_change_eq_neg_writhe_change _ hCW₀ hCW₁
  unfold Ribbon.selfLinking
  rw [hCore, hEdge]
  exact gaussLinking_pushForward_eq _ _ hTimes hConnected hX hSlices hInj hId hC hD hSep ht₀ ht₁

end

end SST.ThinTube

namespace SST.FiniteCore.RubanFiniteCoreFieldCertificate

open Set ThinTube
open scoped ContDiff

noncomputable section

/-- Kelvin transports the actual T015/T062 boundary circulation of the
initial Ruban cross-section. The material loop runs around the meridian. -/
theorem materialMeridian_circulation_eq_Gamma (c : RubanFiniteCoreFieldCertificate)
    {u : Velocity} {p : Helicity.ScalarField} {γ : ℝ × ℝ → Space}
    {times labels : Set ℝ} {domain : Set Space} {t₀ t₁ q : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hLoop : SmoothMaterialLoop u γ times domain labels 0 (2 * Real.pi))
    (hInitial : ∀ θ, γ (t₀, θ) = rubanTubularMap c.g.R0 c.g.b q
      (c.g.aStar * Real.cos θ) (c.g.aStar * Real.sin θ))
    (hVelocity : ∀ x, u (t₀, x) = c.velocity x) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    circulationAlong (fun x => u (t₁, x)) (fun θ => γ (t₁, θ)) 0 (2 * Real.pi) = c.Γ := by
  rw [kelvin_circulation hTimes hConnected hEuler hLoop ht₀ ht₁]
  rw [funext hInitial]
  unfold circulationAlong
  simp_rw [hVelocity,
    fun θ => (hasDerivAt_rubanCrossSectionLoop c.g.R0 c.g.b q c.g.aStar θ).deriv]
  exact c.velocity_boundary_circulation_eq_Gamma q

/-- Distinct Ruban strands retain their exact Gauss linking under a smooth
injective spatial motion. Their separation comes from the initial T061 tube. -/
theorem materialStrands_linking_eq_winding_sub_six (c : RubanFiniteCoreFieldCertificate)
    (m : ℤ) (hχ : ∀ q, c.χ (q + 2 * Real.pi) = c.χ q + (m : ℝ) * (2 * Real.pi))
    {a b : Space} (ha : a ∈ Metric.closedBall 0 1) (hb : b ∈ Metric.closedBall 0 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b)
    {X : ℝ × Space → Space} {times : Set ℝ} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hX : ContDiffOn ℝ 2 X (times ×ˢ univ))
    (hSlices : ∀ t, ContDiff ℝ 1 (fun x => X (t, x)))
    (hInj : ∀ t ∈ times, Function.Injective (fun x => X (t, x)))
    (hId : ∀ x, X (t₀, x) = x) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    gaussLinking (((c.strandTube m hχ).strand c.g.aStar ha).pushForward
        (fun x => X (t₁, x)) (hSlices t₁))
      (((c.strandTube m hχ).strand c.g.aStar hb).pushForward
        (fun x => X (t₁, x)) (hSlices t₁)) = (m : ℝ) - 6 := by
  have hDisjoint : Disjoint (((c.strandTube m hχ).strand c.g.aStar ha).position '' parameterInterval)
      (((c.strandTube m hχ).strand c.g.aStar hb).position '' parameterInterval) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r, _, rfl⟩ ⟨s, _, hEq⟩
    have ha' : ‖a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
    have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    exact c.strandTube_position_ne_of_distinct_labels m hχ ha' hb' ha₂ hb₂ hab r s hEq.symm
  rw [gaussLinking_pushForward_eq _ _ hTimes hConnected hX hSlices hInj hId
    (c.strandTube_strand_contDiff m hχ c.g.aStar ha)
    (c.strandTube_strand_contDiff m hχ c.g.aStar hb) hDisjoint ht₀ ht₁]
  exact c.strandTube_linking_eq_winding_sub_six m hχ ha hb ha₂ hb₂ hab

/-- The transported meridional circulation squared times the transported
strand linking computes the initial helicity, also in any T062 similarity. -/
theorem materialStrandWeight_eq_similarInitialHelicity (c : RubanFiniteCoreFieldCertificate)
    (m : ℤ) (hχ : ∀ q, c.χ (q + 2 * Real.pi) = c.χ q + (m : ℝ) * (2 * Real.pi))
    {Γt Lt : ℝ} (hΓ : Γt = c.Γ) (hLink : Lt = (m : ℝ) - 6)
    (shift : Space) {scale : ℝ} (hScale : 0 < scale) (t₀ : ℝ) :
    Γt ^ 2 * Lt = Helicity.total (rubanFiniteCoreTimeIndependentLift
      (biotSavartVelocity (fluxNormalizedVorticity shift scale c.omega))) univ t₀ := by
  rw [hΓ, hLink, totalHelicity_fluxNormalizedVorticity c.omega_contDiff_one
    c.omega_hasCompactSupport c.omega_div_x_eq_zero shift hScale]
  exact (c.strandTube_total_helicity m hχ t₀).symm

end

end SST.FiniteCore.RubanFiniteCoreFieldCertificate
