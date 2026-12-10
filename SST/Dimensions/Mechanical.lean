import Mathlib.Data.Int.Basic

namespace SST

/-- Exponents of the SI base dimensions mass, length, and time. -/
structure MechanicalDimension where
  mass : ℤ
  length : ℤ
  time : ℤ
  deriving DecidableEq

namespace MechanicalDimension

instance : Mul MechanicalDimension where
  mul a b := ⟨a.mass + b.mass, a.length + b.length, a.time + b.time⟩

instance : Div MechanicalDimension where
  div a b := ⟨a.mass - b.mass, a.length - b.length, a.time - b.time⟩

instance : Pow MechanicalDimension ℕ where
  pow a n := ⟨a.mass * n, a.length * n, a.time * n⟩

def dimensionless : MechanicalDimension := ⟨0, 0, 0⟩
def massDimension : MechanicalDimension := ⟨1, 0, 0⟩
def lengthDimension : MechanicalDimension := ⟨0, 1, 0⟩
def speed : MechanicalDimension := ⟨0, 1, -1⟩
def massDensity : MechanicalDimension := ⟨1, -3, 0⟩
def energyDensity : MechanicalDimension := ⟨1, -1, -2⟩

theorem swirlClockArgument_dimension : (speed / speed) ^ (2 : ℕ) = dimensionless := rfl

theorem massEquivalentDensity_dimension : energyDensity / speed ^ (2 : ℕ) = massDensity := rfl

theorem hornDensity_dimension :
    (massDimension * speed ^ (2 : ℕ)) / (speed ^ (2 : ℕ) * lengthDimension ^ (3 : ℕ)) =
      massDensity := rfl

theorem hornMass_dimension :
    massDensity * speed ^ (2 : ℕ) * lengthDimension ^ (3 : ℕ) / speed ^ (2 : ℕ) =
      massDimension := rfl

end MechanicalDimension
end SST
