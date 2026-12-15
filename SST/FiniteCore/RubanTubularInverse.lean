import SST.FiniteCore.RubanTubularImage

/-!
# Full tubular inverse from a spatial point (RC6.5.1 Block B4)

Given `x ∈ rubanMetricTube R0 b a`, return `(θ(x), u(x), v(x))` depending only on `x`
and the geometry parameters — not on a pre-chosen angular label.

Noncomputable via `Classical.choose` from the B3 preimage existence; not an executable
numerical solver.
-/

namespace SST.FiniteCore

open scoped ContDiff InnerProductSpace Topology

private theorem fact_two_pi_pos : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos⟩

private theorem windowAbs {b : ℝ}
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) : |b| < 1 :=
  abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0)
      (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo),
    lt_of_le_of_lt hb_hi (by norm_num : (39 : ℝ) / 250 < 1)⟩

theorem exists_rubanTubularMapCircle_preimage {R0 b a : ℝ} {x : EulerSpace3}
    (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    (hx : x ∈ rubanMetricTube R0 b a) :
    ∃ θ : AddCircle (2 * Real.pi), ∃ u v : ℝ,
      (u, v) ∈ openDisk a ∧ rubanTubularMapCircle R0 b θ u v = x := by
  have h :=
    rubanTubularMapCircle_range_eq_metricTube
      (R0 := R0) (b := b) (a := a) hR0 hb₀ hb_lo hb_hi ha
  have : x ∈ rubanTubularMapCircleImage R0 b a := by simpa [h] using hx
  exact this

theorem rubanTubularMapCircle_mem_metricTube {R0 b a : ℝ}
    (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    (θ : AddCircle (2 * Real.pi)) {u v : ℝ}
    (huv : (u, v) ∈ openDisk a) :
    rubanTubularMapCircle R0 b θ u v ∈ rubanMetricTube R0 b a := by
  let _ := fact_two_pi_pos
  have hb := windowAbs hb_lo hb_hi
  obtain ⟨t, _, rfl⟩ := AddCircle.eq_coe_Ico θ
  simpa [rubanTubularMapCircle_coe] using
    rubanTubularMap_mem_metricTube (R0 := R0) (b := b) (a := a) (t := t)
      (u := u) (v := v) hR0 hb ha.1.le huv

/-- Noncomputable full inverse: nearest-point angle + normal coordinates. -/
noncomputable def rubanTubularInverse (R0 b a : ℝ)
    (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    (x : EulerSpace3) (hx : x ∈ rubanMetricTube R0 b a) :
    AddCircle (2 * Real.pi) × ℝ × ℝ :=
  let hex := exists_rubanTubularMapCircle_preimage (x := x) hR0 hb₀ hb_lo hb_hi ha hx
  let θ := Classical.choose hex
  let huvx := Classical.choose_spec hex
  let u := Classical.choose huvx
  let hvx := Classical.choose_spec huvx
  let v := Classical.choose hvx
  (θ, u, v)

private theorem rubanTubularInverse_spec {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    {x : EulerSpace3} (hx : x ∈ rubanMetricTube R0 b a) :
    let inv := rubanTubularInverse R0 b a hR0 hb₀ hb_lo hb_hi ha x hx
    (inv.2.1, inv.2.2) ∈ openDisk a ∧
      rubanTubularMapCircle R0 b inv.1 inv.2.1 inv.2.2 = x := by
  unfold rubanTubularInverse
  set hex := exists_rubanTubularMapCircle_preimage (x := x) hR0 hb₀ hb_lo hb_hi ha hx
  set θ := Classical.choose hex
  set huvx := Classical.choose_spec hex
  set u := Classical.choose huvx
  set hvx := Classical.choose_spec huvx
  set v := Classical.choose hvx
  exact Classical.choose_spec hvx

theorem rubanTubularInverse_right_inv {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    {x : EulerSpace3} (hx : x ∈ rubanMetricTube R0 b a) :
    rubanTubularMapCircle R0 b
        (rubanTubularInverse R0 b a hR0 hb₀ hb_lo hb_hi ha x hx).1
        (rubanTubularInverse R0 b a hR0 hb₀ hb_lo hb_hi ha x hx).2.1
        (rubanTubularInverse R0 b a hR0 hb₀ hb_lo hb_hi ha x hx).2.2 = x :=
  (rubanTubularInverse_spec hR0 hb₀ hb_lo hb_hi ha hx).2

theorem rubanTubularInverse_mem_disk {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    {x : EulerSpace3} (hx : x ∈ rubanMetricTube R0 b a) :
    ((rubanTubularInverse R0 b a hR0 hb₀ hb_lo hb_hi ha x hx).2.1,
      (rubanTubularInverse R0 b a hR0 hb₀ hb_lo hb_hi ha x hx).2.2) ∈ openDisk a :=
  (rubanTubularInverse_spec hR0 hb₀ hb_lo hb_hi ha hx).1

theorem rubanTubularInverse_left_inv {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    (θ : AddCircle (2 * Real.pi)) {u v : ℝ}
    (huv : (u, v) ∈ openDisk a) :
    rubanTubularInverse R0 b a hR0 hb₀ hb_lo hb_hi ha
        (rubanTubularMapCircle R0 b θ u v)
        (rubanTubularMapCircle_mem_metricTube hR0 hb_lo hb_hi ha θ huv) =
      (θ, u, v) := by
  set x := rubanTubularMapCircle R0 b θ u v
  set hx := rubanTubularMapCircle_mem_metricTube hR0 hb_lo hb_hi ha θ huv
  set inv := rubanTubularInverse R0 b a hR0 hb₀ hb_lo hb_hi ha x hx
  have hfwd : rubanTubularMapCircle R0 b inv.1 inv.2.1 inv.2.2 = x :=
    rubanTubularInverse_right_inv hR0 hb₀ hb_lo hb_hi ha hx
  have hdisk := rubanTubularInverse_mem_disk hR0 hb₀ hb_lo hb_hi ha hx
  have hinj :=
    rubanTubularMapCircle_injective (R0 := R0) (b := b) (a := a)
      hR0 hb₀ hb_lo hb_hi ha inv.1 θ inv.2.1 inv.2.2 u v hdisk huv
  have heq :
      rubanTubularMapCircle R0 b inv.1 inv.2.1 inv.2.2 =
        rubanTubularMapCircle R0 b θ u v := by
    simpa [x] using hfwd
  obtain ⟨hθ, hu, hv⟩ := hinj heq
  apply Prod.ext
  · exact hθ
  · apply Prod.ext <;> assumption

end SST.FiniteCore
