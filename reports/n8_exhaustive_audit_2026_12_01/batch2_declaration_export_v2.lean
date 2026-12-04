import Lean
import Lean.Util.CollectAxioms
import Fresh.Cert.G000S3
import Fresh.Cert.G000S4
import Fresh.Cert.G124S2
import Fresh.CertRR.B28993
import Fresh.CertRR.B09836
import Fresh.CertRS.B29062
import Fresh.CertRS.B04438

open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let targets := #[`Fresh.LandingRule.landing_rule, `Fresh.LandingRule.landing_isLeast, `Fresh.LandingCert.landing_cert, `Fresh.LandingCert.landing_cert_alive, `Fresh.Localisation.localisation, `Fresh.Cert.G000S3.inst_arr, `Fresh.Cert.G000S4.inst_arr, `Fresh.CertRR.R28993.inst_arr, `Fresh.CertRS.R29062.inst_arr, `Fresh.Cert.G124S2.inst_arr, `Fresh.CertRR.R09836.inst_arr, `Fresh.CertRS.R04438.inst_arr]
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
