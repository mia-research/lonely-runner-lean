import Lean
import Lean.Util.CollectAxioms
import Fresh.TailWidthCert

open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  for modName in env.header.moduleNames do
    if modName.toString.startsWith "Fresh." then
      liftIO <| IO.println ("AUDIT_IMPORT " ++ (Json.mkObj [("module", toJson modName.toString)]).compress)
  let targets := #[`Fresh.TailStrip49.roots_cover, `Fresh.TailStrip49.of_checkFirstWith, `Fresh.TailStrip49.bandClearPoint_of_check, `Fresh.TailStrip49.tailStrip49_lands_of_check, `Fresh.TailStrip49Cert.pairN_sound, `Fresh.TailStrip49Cert.chunkOK_mem, `Fresh.TailStrip49Cert.checkCode_sound, `Fresh.TailStrip49Cert.cells_of_slices, `Fresh.TailWidthCert.widthLeafOK_sound, `Fresh.TailWidthCert.checkWCode_sound, `Fresh.TailWidthCert.widthCells_of_slices, `Fresh.TailWidthCert.bandClearPoint_of_retained_cell]
  let mut todo := targets.toList
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    seen := seen.insert name
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if modName.toString.startsWith "Fresh." then
        let info ← getConstInfo name
        let names := info.getUsedConstantsAsSet.toList
        todo := names ++ todo
        let kind := match info with
          | .axiomInfo _ => "axiom"
          | .defnInfo _ => "def"
          | .thmInfo _ => "theorem"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quot"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
        let deps := info.getUsedConstantsAsSet.toList.map Name.toString
        let row := Json.mkObj [("name", toJson name.toString), ("module", toJson modName.toString), ("kind", toJson kind), ("direct_constants", toJson deps)]
        liftIO <| IO.println ("AUDIT_DECL " ++ row.compress)
  for name in targets do
    let info ← getConstInfo name
    let fmt ← liftTermElabM do PrettyPrinter.ppExpr info.type
    let axs ← collectAxioms name
    let row := Json.mkObj [("name", toJson name.toString), ("type", toJson fmt.pretty), ("axioms", toJson (axs.toList.map Name.toString))]
    liftIO <| IO.println ("AUDIT_TARGET " ++ row.compress)
