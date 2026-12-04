import Lean
import Lean.Util.CollectAxioms
import Fresh.Cert.G000S2
import Fresh.Cert.G000S3
import Fresh.Cert.G000S4
import Fresh.Cert.G000S5
import Fresh.Cert.G029S1
import Fresh.Cert.G032S3
import Fresh.Cert.G124S2
import Fresh.CertRR.B09836
import Fresh.CertRR.B28993
import Fresh.CertRS.B04438
import Fresh.CertRS.B29062
import Fresh.Framework
import Fresh.LandingCert
import Fresh.LandingRule
import Fresh.Localisation
import Fresh.Nv_Defs
import Fresh.Strip49.S04C0422
import Fresh.TailStrip49CertCode
import Fresh.TailStrip49Compute
import Fresh.TailW.cap17.S26C0000
import Fresh.TailW.cap51.S01C0590
import Fresh.TailWidthCertCode
import Fresh.WindowFirstOrder
import Fresh.WindowGeneral

open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if modName.toString.startsWith "Fresh." then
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
  for name in #[`Fresh.LandingRule.landing_rule, `Fresh.LandingRule.landing_isLeast, `Fresh.LandingCert.landing_cert, `Fresh.LandingCert.landing_cert_alive, `Fresh.Localisation.localisation, `Fresh.Cert.G000S3.inst_arr, `Fresh.Cert.G000S4.inst_arr, `Fresh.CertRR.R28993.inst_arr, `Fresh.CertRS.R29062.inst_arr] do
    let info ← getConstInfo name
    let fmt ← liftTermElabM do PrettyPrinter.ppExpr info.type
    let axs ← collectAxioms name
    let row := Json.mkObj [("name", toJson name.toString), ("type", toJson fmt.pretty), ("axioms", toJson (axs.toList.map Name.toString))]
    liftIO <| IO.println ("AUDIT_TARGET " ++ row.compress)
