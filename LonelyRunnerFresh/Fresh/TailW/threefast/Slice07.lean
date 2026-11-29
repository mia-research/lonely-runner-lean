import Fresh.TailWidthCert
import Fresh.TailW.threefast.S07C0000
import Fresh.TailW.threefast.S07C0001

namespace Fresh.TailWidthCert.TailW.threefast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem threefast_slice07 : ∀ t ∈ rootTuples 7, WidthOK 2 17 6 (rootOf t) := by
  have h0 : WSeg (WidthOK 2 17 6) 7 0 5999 := wseg_of_chunk (by decide) (by decide) threefast_s07c0000
  have h1 : WSeg (WidthOK 2 17 6) 7 0 8855 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) threefast_s07c0001) rfl
  exact wslice_of_seg h1 (by decide +kernel)

#print axioms threefast_slice07

end Fresh.TailWidthCert.TailW.threefast
