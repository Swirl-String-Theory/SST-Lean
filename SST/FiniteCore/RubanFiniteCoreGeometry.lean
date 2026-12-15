import SST.FiniteCore.RubanTubularCertificate
import SST.FiniteCore.RubanTubularSmooth
import SST.FiniteCore.RubanAnalytic

/-!
# RC7-V0: concrete certified finite-core geometry interface

Bundles the RC6.5.2 tubular certificate and smooth diffeomorphism with an interior
support radius `aStar` satisfying `0 < aStar < a < rubanReachCandidate R0`.

The deprecated adapter `toEmbeddedTubularChart` (`chartCertified := True`) is
**not** used as an RC7 geometry witness.
-/

namespace SST.FiniteCore

open scoped ContDiff

/-- RC7 finite-core geometry: certified tube of radius `a` with interior support
radius `aStar`. Cartesian normal coordinates throughout. -/
structure RubanFiniteCoreGeometry where
  R0 : ℝ
  b : ℝ
  a : ℝ
  aStar : ℝ
  hR0 : 0 < R0
  hb0_ne : b ≠ 0
  hb_lo : (3 : ℝ) / 20 ≤ b
  hb_hi : b ≤ 39 / 250
  hadm : RubanTubeRadiusAdmissible R0 a
  haStar_pos : 0 < aStar
  haStar_lt_a : aStar < a
  /-- Concrete B1–B4 certificate (not the deprecated `chartCertified` adapter). -/
  certificate : RubanEmbeddedTubularCertificate
  certificate_R0 : certificate.R0 = R0
  certificate_b : certificate.b = b
  certificate_a : certificate.a = a

/-- The B5 smooth diffeomorphism recovered from the certificate. -/
noncomputable def RubanFiniteCoreGeometry.smoothDiffeomorphism
    (g : RubanFiniteCoreGeometry) :
    RubanSmoothTubularDiffeomorphism g.certificate.hR0 g.certificate.hb_lo
      g.certificate.hb_hi g.certificate.hadm :=
  g.certificate.smoothDiffeomorphism

theorem RubanFiniteCoreGeometry.a_pos (g : RubanFiniteCoreGeometry) : 0 < g.a :=
  g.hadm.1

theorem RubanFiniteCoreGeometry.a_lt_reach (g : RubanFiniteCoreGeometry) :
    g.a < rubanReachCandidate g.R0 :=
  g.hadm.2

theorem RubanFiniteCoreGeometry.aStar_lt_reach (g : RubanFiniteCoreGeometry) :
    g.aStar < rubanReachCandidate g.R0 :=
  lt_trans g.haStar_lt_a g.hadm.2

theorem RubanFiniteCoreGeometry.hb0 (g : RubanFiniteCoreGeometry) : 0 ≤ g.b :=
  le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) g.hb_lo

theorem RubanFiniteCoreGeometry.hb1 (g : RubanFiniteCoreGeometry) : g.b < 1 :=
  lt_of_le_of_lt g.hb_hi (by norm_num)

/-- Support disk of the finite-core profile (strictly inside the certified tube). -/
def RubanFiniteCoreGeometry.supportDisk (g : RubanFiniteCoreGeometry) : Set (ℝ × ℝ) :=
  openDisk g.aStar

theorem RubanFiniteCoreGeometry.supportDisk_subset_tubeDisk (g : RubanFiniteCoreGeometry) :
    g.supportDisk ⊆ openDisk g.a :=
  openDisk_mono g.haStar_pos.le g.haStar_lt_a.le

/-- Build geometry from an existing certificate and an interior support radius. -/
noncomputable def rubanFiniteCoreGeometry_ofCertificate
    (c : RubanEmbeddedTubularCertificate) (aStar : ℝ)
    (haStar_pos : 0 < aStar) (haStar_lt_a : aStar < c.a) :
    RubanFiniteCoreGeometry where
  R0 := c.R0
  b := c.b
  a := c.a
  aStar := aStar
  hR0 := c.hR0
  hb0_ne := c.hb0_ne
  hb_lo := c.hb_lo
  hb_hi := c.hb_hi
  hadm := c.hadm
  haStar_pos := haStar_pos
  haStar_lt_a := haStar_lt_a
  certificate := c
  certificate_R0 := rfl
  certificate_b := rfl
  certificate_a := rfl

/-- Convenience: half-reach tube with support radius `a/2`. -/
noncomputable def rubanFiniteCoreGeometry_halfReach (R0 b : ℝ)
    (hR0 : 0 < R0) (hb0_ne : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    RubanFiniteCoreGeometry :=
  let c := rubanTubularCertificate_halfReach R0 b hR0 hb0_ne hb_lo hb_hi
  rubanFiniteCoreGeometry_ofCertificate c (c.a / 2)
    (half_pos c.hadm.1) (half_lt_self c.hadm.1)

/-- Explicit: `aStar` is a mathematical support radius, not a physical core radius. -/
def RubanFiniteCorePhysicalCoreRadiusClaimed : Prop := False

theorem RubanFiniteCorePhysicalCoreRadiusClaimed_not_claimed :
    ¬ RubanFiniteCorePhysicalCoreRadiusClaimed :=
  fun h => h

/-- Explicit: deprecated `chartCertified` adapter is not an RC7 geometry witness. -/
def RubanFiniteCoreDeprecatedAdapterIsWitness : Prop := False

theorem RubanFiniteCoreDeprecatedAdapterIsWitness_not_claimed :
    ¬ RubanFiniteCoreDeprecatedAdapterIsWitness :=
  fun h => h

end SST.FiniteCore
