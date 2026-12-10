import SST.Constants.CanonV0836
import Lean.Data.Json

open Lean SST.CanonV0836

private def constantId (id : Constant) : String :=
  (reprStr id).splitOn "." |>.getLast!

private def displayFormula : Formula → String
  | .ref id => constantId id
  | .scalar value => value
  | .mul a b => s!"({displayFormula a} * {displayFormula b})"
  | .div a b => s!"({displayFormula a} / {displayFormula b})"
  | .pow a n => s!"({displayFormula a} ^ {n})"
  | .sub a b => s!"({displayFormula a} - {displayFormula b})"
  | .sqrt a => s!"sqrt({displayFormula a})"

private def massUseLabel : ElectronMassUse → String
  | .externalTarget => "externalTarget"
  | .direct => "direct"
  | .inherited => "inherited"
  | .cancelsInReducedForm => "cancelsInReducedForm"
  | .absentFromDeclaredRoute => "absentFromDeclaredRoute"
  | .unfixedInput => "unfixedInput"
  | .invalidatedHistoricalLineage => "invalidatedHistoricalLineage"

private def row (id : Constant) : Json :=
  let e := entry id
  Json.mkObj [
    ("id", toJson (constantId id)),
    ("symbol", toJson e.symbol),
    ("siExponents", toJson e.dimension.exponents),
    ("origin", toJson ((reprStr e.origin).splitOn "." |>.getLast!)),
    ("source", Json.mkObj [
      ("document", toJson (match e.source.document with
        | .mainCanon => "mainCanon"
        | .researchTrack => "researchTrack")),
      ("line", toJson e.source.line),
      ("anchor", toJson e.source.anchor)]),
    ("formula", toJson (e.formula.map displayFormula)),
    ("inputs", toJson ((directInputs id).map constantId)),
    ("electronMassUse", toJson (massUseLabel (electronMassUse id))),
    ("electronMassInSourceRoute", toJson (sourceDependsOn id .electronMass)),
    ("electronMassAfterReduction", toJson (dependsOn id .electronMass)),
    ("massFreeForm", toJson (e.massFreeForm.map displayFormula)),
    ("provenance", toJson e.provenance)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("canonVersion", toJson "0.8.36"),
    ("baseUnitOrder", toJson ["kg", "m", "s", "A", "K", "mol", "cd"]),
    ("constants", toJson (inventory.map row))]).pretty
