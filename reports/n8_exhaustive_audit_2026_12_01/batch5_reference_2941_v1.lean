import Fresh.BandWin2941Grand
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
#print axioms Fresh.BandWin2941Grand.bandWin2941_tranche
#check Fresh.BandWin2941Grand.bandWin2941_tranche
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    if n.toString.startsWith "Fresh." then
      liftIO <| IO.println ("AUDIT_IMPORT " ++ (Json.mkObj [("module", toJson n.toString)]).compress)
