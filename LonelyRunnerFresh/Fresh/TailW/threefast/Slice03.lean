import Fresh.TailWidthCert
import Fresh.TailW.threefast.S03C0000
import Fresh.TailW.threefast.S03C0001
import Fresh.TailW.threefast.S03C0002

namespace Fresh.TailWidthCert.TailW.threefast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem threefast_slice03 : ∀ t ∈ rootTuples 3, WidthOK 2 17 6 (rootOf t) := by
  have h0 : WSeg (WidthOK 2 17 6) 3 0 5999 := wseg_of_chunk (by decide) (by decide) threefast_s03c0000
  have h1 : WSeg (WidthOK 2 17 6) 3 0 11998 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) threefast_s03c0001) rfl
  have h2 : WSeg (WidthOK 2 17 6) 3 0 17550 := wseg_join h1 (wseg_of_chunk (by decide) (by decide) threefast_s03c0002) rfl
  exact wslice_of_seg h2 (by decide +kernel)

#print axioms threefast_slice03

end Fresh.TailWidthCert.TailW.threefast
