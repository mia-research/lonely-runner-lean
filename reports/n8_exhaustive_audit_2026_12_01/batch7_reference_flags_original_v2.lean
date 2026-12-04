import LonelyRunner.LRC.Theorem121_Main
import LonelyRunner.LRC.Theorem52_Weyl
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
#print axioms joint_fine_cell_exists
#check joint_fine_cell_exists
#print axioms theorem52_nonempty_structured
#check theorem52_nonempty_structured
#print axioms theorem52_nonempty_DI
#check theorem52_nonempty_DI
#print axioms theorem52_nonempty_ModDI
#check theorem52_nonempty_ModDI
#print axioms theorem101_DI
#check theorem101_DI
#print axioms theorem111_ModDI
#check theorem111_ModDI
#print axioms theorem121_LRC
#check theorem121_LRC
#print axioms theorem121_LRC_real
#check theorem121_LRC_real
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    if n.toString.startsWith "LonelyRunner." then
      liftIO <| IO.println ("AUDIT_IMPORT " ++ (Json.mkObj [("module", toJson n.toString)]).compress)
