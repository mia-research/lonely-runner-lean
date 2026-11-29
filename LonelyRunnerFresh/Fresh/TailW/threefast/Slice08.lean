import Fresh.TailWidthCert
import Fresh.TailW.threefast.S08C0000
import Fresh.TailW.threefast.S08C0001

namespace Fresh.TailWidthCert.TailW.threefast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem threefast_slice08 : ∀ t ∈ rootTuples 8, WidthOK 2 17 6 (rootOf t) := by
  have h0 : WSeg (WidthOK 2 17 6) 8 0 5999 := wseg_of_chunk (by decide) (by decide) threefast_s08c0000
  have h1 : WSeg (WidthOK 2 17 6) 8 0 7315 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) threefast_s08c0001) rfl
  exact wslice_of_seg h1 (by decide +kernel)

#print axioms threefast_slice08

end Fresh.TailWidthCert.TailW.threefast
