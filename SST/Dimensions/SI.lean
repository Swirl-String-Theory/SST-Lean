import SST.Dimensions.Mechanical

namespace SST

/-- Exponents of kg, m, s, A, K, mol and cd, in that order. -/
structure SIDimension extends MechanicalDimension where
  current : ℤ := 0
  temperature : ℤ := 0
  amount : ℤ := 0
  luminousIntensity : ℤ := 0
  deriving DecidableEq

namespace SIDimension

instance : Mul SIDimension where
  mul a b := ⟨a.toMechanicalDimension * b.toMechanicalDimension,
    a.current + b.current, a.temperature + b.temperature,
    a.amount + b.amount, a.luminousIntensity + b.luminousIntensity⟩

instance : Div SIDimension where
  div a b := ⟨a.toMechanicalDimension / b.toMechanicalDimension,
    a.current - b.current, a.temperature - b.temperature,
    a.amount - b.amount, a.luminousIntensity - b.luminousIntensity⟩

instance : Pow SIDimension ℕ where
  pow a n := ⟨a.toMechanicalDimension ^ n, a.current * n, a.temperature * n,
    a.amount * n, a.luminousIntensity * n⟩

def exponents (d : SIDimension) : List ℤ :=
  [d.mass, d.length, d.time, d.current, d.temperature, d.amount, d.luminousIntensity]

/-- A square root has integer SI exponents exactly when all seven exponents are even. -/
def squareRoot (d : SIDimension) : Option SIDimension :=
  let root : SIDimension := ⟨⟨d.mass / 2, d.length / 2, d.time / 2⟩,
    d.current / 2, d.temperature / 2, d.amount / 2, d.luminousIntensity / 2⟩
  if root ^ (2 : ℕ) = d then some root else none

end SIDimension
end SST
