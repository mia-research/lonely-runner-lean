import Fresh.TailSlowWidth
import Fresh.TailStrip49Checked
import Fresh.TailTwoFast
import Fresh.ReachUtcProof
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
#print axioms Fresh.TailStrip49.smallSlowWidthCheck
#check Fresh.TailStrip49.smallSlowWidthCheck
#print axioms Fresh.TailStrip49.slowCap51WidthCheck
#check Fresh.TailStrip49.slowCap51WidthCheck
#print axioms Fresh.TailStrip49.stripCheck
#check Fresh.TailStrip49.stripCheck
#print axioms Fresh.TailStrip49.twoFastWidthCheck
#check Fresh.TailStrip49.twoFastWidthCheck
#print axioms Fresh.TailStrip49.threeFastWidthCheck
#check Fresh.TailStrip49.threeFastWidthCheck
#print axioms Fresh.TailStrip49.bandClearPoint_of_slow_cap17
#check Fresh.TailStrip49.bandClearPoint_of_slow_cap17
#print axioms Fresh.TailStrip49.tailStrip49_clearPoint
#check Fresh.TailStrip49.tailStrip49_clearPoint
#print axioms Fresh.TailStrip49.bandClearPoint_of_twoFast
#check Fresh.TailStrip49.bandClearPoint_of_twoFast
#print axioms Fresh.TailStrip49.bandClearPoint_of_threeFast
#check Fresh.TailStrip49.bandClearPoint_of_threeFast
#print axioms Fresh.M4Cert.unrestricted_false
#check Fresh.M4Cert.unrestricted_false
#print Fresh.MechDataBatch.M4CertSound
theorem N8Audit_legacyM4CertSound_impossible (n : Fin 7 → ℤ) : ¬Fresh.MechDataBatch.M4CertSound n := by
  intro h
  obtain ⟨rho,hpos,hfine,hchain⟩ := Fresh.M4Cert.unrestricted_false
  exact h rho _ _ _ _ hpos hfine hchain
#print axioms N8Audit_legacyM4CertSound_impossible
#check N8Audit_legacyM4CertSound_impossible
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    if n.toString.startsWith "Fresh." then
      liftIO <| IO.println ("AUDIT_IMPORT " ++ (Json.mkObj [("module", toJson n.toString)]).compress)
