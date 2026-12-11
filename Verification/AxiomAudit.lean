import SST
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab.Command

private structure RegistryEntry where
  id : String
  declarations : Option (Array String)
  deriving FromJson

private structure Registry where
  theorems : Array RegistryEntry
  deriving FromJson

private def trustedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def projectModules : IO (Array Name) := do
  let files ← System.FilePath.walkDir "SST"
  return #[`SST] ++ (files.filterMap fun path =>
    if path.extension == some "lean" then
      some ((path.withExtension "").components.foldl Name.str .anonymous)
    else none)

run_cmd do
  let raw ← IO.FS.readFile "THEOREM_REGISTRY.json"
  let registry ← ofExcept (Json.parse raw >>= fromJson? (α := Registry))
  let env ← getEnv
  let modules ← projectModules
  let mut audited : Std.HashMap Name (Array Name) := {}
  for moduleName in modules do
    let some index := env.getModuleIdx? moduleName
      | throwError "Project module {moduleName} is missing from the SST import graph"
    for info in env.header.moduleData[index.toNat]!.constants do
      if let .axiomInfo _ := info then
        throwError "Project axiom {info.name} in {moduleName}"
      let axioms ← collectAxioms info.name
      let forbidden := axioms.filter fun axiomName => !(trustedAxioms.contains axiomName)
      unless forbidden.isEmpty do
        throwError "{info.name} depends on disallowed axioms {forbidden.toList}"
      if let .thmInfo _ := info then
        audited := audited.insert info.name axioms

  let mut declarations := #[]
  for entry in registry.theorems do
    for declaration in entry.declarations.getD #[] do
      let name := declaration.toName
      let some axioms := audited[name]?
        | throwError "{entry.id} declaration {name} is missing or is not an SST theorem"
      declarations := declarations.push (Json.mkObj [
        ("theorem_id", toJson entry.id),
        ("name", toJson name.toString),
        ("axioms", toJson (axioms.map Name.toString))])
  liftIO <| IO.println (Json.mkObj [
    ("modules", toJson (modules.map Name.toString)),
    ("declarations", toJson declarations)]).compress
