import Mathlib.Analysis.Calculus.ContDiff.Basic
import SST.FiniteCore.RubanTubularDifferential
import SST.FiniteCore.RubanTubularDeterminant
import SST.FiniteCore.RubanTubularImage
import SST.FiniteCore.RubanTubularInverse
import SST.FiniteCore.RubanTubularSmooth
import SST.FiniteCore.TwistClosure.ClosedTwoForm

/-!
# Concrete Ruban tubular certificate (RC6.5.1 / T049)

Extends the RC6.5 coordinate-level certificate with actual witnesses for the Fréchet
derivative, determinant bridge, circle injectivity, exact metric-tube image, and
full inverse. The smooth diffeomorphism is available from the B5 certificate
adapter below. The original interface retains its RC6.5.1 status fields.

The legacy adapter `toEmbeddedTubularChart` still sets `chartCertified := True` and
is retained only as a **deprecated** historical compatibility interface. It must
not satisfy a future RC7 physical geometry gate.
-/

namespace SST.FiniteCore

open Real
open scoped ContDiff

/-- RC6.5.1 manifold-level status string (PARTIAL — B5 atlas gluing open). -/
def rubanTubularManifoldLevelStatus_RC651 : String :=
  "RC6.5.1_PARTIAL: FDERIV+DET+CIRCLE_INJ+EXACT_IMAGE+FULL_INVERSE; \
LOCAL_IFT_CLM_EQUIV_AND_S1_DISK_DIFFEO_OPEN"

theorem rubanTubularManifoldLevelStatus_RC651_recorded :
    rubanTubularManifoldLevelStatus_RC651 =
      "RC6.5.1_PARTIAL: FDERIV+DET+CIRCLE_INJ+EXACT_IMAGE+FULL_INVERSE; \
LOCAL_IFT_CLM_EQUIV_AND_S1_DISK_DIFFEO_OPEN" :=
  rfl

/-- Concrete tubular geometry certificate with RC6.5.1 Block B1–B4 witnesses. -/
structure RubanEmbeddedTubularCertificate where
  R0 : ℝ
  b : ℝ
  a : ℝ
  hR0 : 0 < R0
  hb0_ne : b ≠ 0
  hb_lo : (3 : ℝ) / 20 ≤ b
  hb_hi : b ≤ 39 / 250
  hadm : RubanTubeRadiusAdmissible R0 a
  contDiff :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2)
  hasFDeriv :
    ∀ t u v, HasFDerivAt (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2)
      (rubanTubularMapCLM R0 b t u v) (t, u, v)
  det_eq :
    ∀ t u v,
      rubanTubularMap_fderiv_det R0 b t u v = rubanTubularJacobianAngular R0 b t u v
  det_pos :
    ∀ t u v, Real.sqrt (u ^ 2 + v ^ 2) ≤ a →
      0 < rubanTubularMap_fderiv_det R0 b t u v
  injective_period :
    ∀ t s u v p q,
      t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      (u, v) ∈ openDisk a →
      (p, q) ∈ openDisk a →
      rubanTubularMap R0 b t u v = rubanTubularMap R0 b s p q →
      t = s ∧ u = p ∧ v = q
  injective_circle :
    ∀ θ φ u v p q,
      (u, v) ∈ openDisk a →
      (p, q) ∈ openDisk a →
      rubanTubularMapCircle R0 b θ u v = rubanTubularMapCircle R0 b φ p q →
      θ = φ ∧ u = p ∧ v = q
  range_eq_metricTube :
    rubanTubularMapCircleImage R0 b a = rubanMetricTube R0 b a
  metricTube_open : IsOpen (rubanMetricTube R0 b a)
  inverse_right :
    ∀ x (hx : x ∈ rubanMetricTube R0 b a),
      rubanTubularMapCircle R0 b
          (rubanTubularInverse R0 b a hR0 hb0_ne hb_lo hb_hi hadm x hx).1
          (rubanTubularInverse R0 b a hR0 hb0_ne hb_lo hb_hi hadm x hx).2.1
          (rubanTubularInverse R0 b a hR0 hb0_ne hb_lo hb_hi hadm x hx).2.2 = x
  inverse_left :
    ∀ θ u v (huv : (u, v) ∈ openDisk a),
      rubanTubularInverse R0 b a hR0 hb0_ne hb_lo hb_hi hadm
          (rubanTubularMapCircle R0 b θ u v)
          (rubanTubularMapCircle_mem_metricTube hR0 hb_lo hb_hi hadm θ huv) =
        (θ, u, v)
  jacobian_gt :
    ∀ t u v, Real.sqrt (u ^ 2 + v ^ 2) ≤ a →
      rubanTubularJacobianFactor R0 b t u v > (0.6875 : ℝ)
  /-- Label-conditioned normal coords (historical; not the full inverse). -/
  inverseCoords_right :
    ∀ t u v, |b| < 1 →
      rubanTubularInverseCoords R0 b t (rubanTubularMap R0 b t u v) = (u, v)
  manifoldStatus : String
  manifoldStatus_eq : manifoldStatus = rubanTubularManifoldLevelStatus_RC651
  /-- Explicit: quotient ContDiff diffeomorphism is not claimed. -/
  quotientDiffeo_not_claimed : ¬ RubanTubularQuotientDiffeomorphismClaimed

/-- Build an RC6.5.1 certificate for any admissible radius on the primary window. -/
noncomputable def rubanEmbeddedTubularCertificate
    (R0 b a : ℝ) (hR0 : 0 < R0) (hb0_ne : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (hadm : RubanTubeRadiusAdmissible R0 a) :
    RubanEmbeddedTubularCertificate where
  R0 := R0
  b := b
  a := a
  hR0 := hR0
  hb0_ne := hb0_ne
  hb_lo := hb_lo
  hb_hi := hb_hi
  hadm := hadm
  contDiff := by
    have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
    have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
    exact rubanTubularMap_contDiff hR0 hb0 hb1
  hasFDeriv := by
    have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
    have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
    intro t u v
    exact rubanTubularMap_hasFDerivAt hR0 hb0 hb1 t u v
  det_eq := by
    have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
    have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
    intro t u v
    exact rubanTubularMap_fderiv_det_eq hR0 hb0 hb1
  det_pos := fun t u v huv =>
    rubanTubularMap_fderiv_det_pos (t := t) (u := u) (v := v)
      hR0 hb_lo hb_hi hadm.1.le hadm.2 huv
  injective_period :=
    rubanTubularMap_injOn_period_disk hR0 hb0_ne hb_lo hb_hi hadm
  injective_circle :=
    rubanTubularMapCircle_injective hR0 hb0_ne hb_lo hb_hi hadm
  range_eq_metricTube :=
    rubanTubularMapCircle_range_eq_metricTube hR0 hb0_ne hb_lo hb_hi hadm
  metricTube_open := rubanMetricTube_isOpen R0 b a
  inverse_right := fun x hx =>
    rubanTubularInverse_right_inv hR0 hb0_ne hb_lo hb_hi hadm hx
  inverse_left := fun θ u v huv =>
    rubanTubularInverse_left_inv hR0 hb0_ne hb_lo hb_hi hadm θ huv
  jacobian_gt := fun t u v huv =>
    rubanTubularJacobianFactor_gt_amendmentF (t := t) (u := u) (v := v)
      hR0 hb_lo hb_hi hadm.1.le hadm.2 huv
  inverseCoords_right := fun t u v hb =>
    rubanTubularInverseCoords_right_inv (t := t) (u := u) (v := v) hR0 hb
  manifoldStatus := rubanTubularManifoldLevelStatus_RC651
  manifoldStatus_eq := rubanTubularManifoldLevelStatus_RC651_recorded
  quotientDiffeo_not_claimed := rubanTubularQuotientDiffeomorphism_not_claimed

/-- **Deprecated** historical adapter: discharges `chartCertified` as `True`.
Do not use this as a future RC7 physical geometry witness. -/
noncomputable def toEmbeddedTubularChart (c : RubanEmbeddedTubularCertificate) :
    TwistClosure.EmbeddedTubularChart EulerSpace3 where
  axis := rubanCenterline c.R0 c.b
  radius := c.a
  radius_pos := c.hadm.1
  chartCertified := True

/-- The B1–B4 certificate yields the B5 diffeomorphism on the same tube. -/
noncomputable def RubanEmbeddedTubularCertificate.smoothDiffeomorphism
    (c : RubanEmbeddedTubularCertificate) :
    RubanSmoothTubularDiffeomorphism c.hR0 c.hb_lo c.hb_hi c.hadm :=
  rubanTubularSmoothDiffeomorphism c.hR0 c.hb_lo c.hb_hi c.hadm

theorem RubanEmbeddedTubularCertificate.smoothDiffeomorphism_exists
    (c : RubanEmbeddedTubularCertificate) :
    Nonempty (RubanSmoothTubularDiffeomorphism c.hR0 c.hb_lo c.hb_hi c.hadm) :=
  ⟨c.smoothDiffeomorphism⟩

/-- The historical adapter discharges `chartCertified` as `True` (deprecated). -/
theorem toEmbeddedTubularChart_chartCertified (c : RubanEmbeddedTubularCertificate) :
    (toEmbeddedTubularChart c).chartCertified :=
  trivial

/-- Convenience instance for half the certified reach radius. -/
noncomputable def rubanTubularCertificate_halfReach (R0 b : ℝ)
    (hR0 : 0 < R0) (hb0_ne : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    RubanEmbeddedTubularCertificate :=
  let a := rubanReachCandidate R0 / 2
  have hρ : 0 < rubanReachCandidate R0 := by
    unfold rubanReachCandidate; positivity
  have ha_pos : 0 < a := half_pos hρ
  have ha_lt : a < rubanReachCandidate R0 := half_lt_self hρ
  rubanEmbeddedTubularCertificate R0 b a hR0 hb0_ne hb_lo hb_hi ⟨ha_pos, ha_lt⟩

theorem rubanTubularCertificate_halfReach_radius_pos (R0 b : ℝ)
    (hR0 : 0 < R0) (hb0_ne : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    0 < (rubanTubularCertificate_halfReach R0 b hR0 hb0_ne hb_lo hb_hi).a :=
  (rubanTubularCertificate_halfReach R0 b hR0 hb0_ne hb_lo hb_hi).hadm.1

theorem rubanTubularCertificate_halfReach_radius_lt_reach (R0 b : ℝ)
    (hR0 : 0 < R0) (hb0_ne : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    (rubanTubularCertificate_halfReach R0 b hR0 hb0_ne hb_lo hb_hi).a <
      rubanReachCandidate R0 :=
  (rubanTubularCertificate_halfReach R0 b hR0 hb0_ne hb_lo hb_hi).hadm.2

/-- Audit note: legacy consumers of `toEmbeddedTubularChart` still receive
`chartCertified := True`. They are not promoted to RC6.5.1 mathematical acceptance. -/
def rubanLegacyChartAdapterAudit : String :=
  "DEPRECATED_ADAPTER: toEmbeddedTubularChart.chartCertified=True; \
not a Story-3 acceptance witness; not an RC7 physical gate"

theorem rubanLegacyChartAdapterAudit_recorded :
    rubanLegacyChartAdapterAudit =
      "DEPRECATED_ADAPTER: toEmbeddedTubularChart.chartCertified=True; \
not a Story-3 acceptance witness; not an RC7 physical gate" :=
  rfl

end SST.FiniteCore
