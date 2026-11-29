import Fresh.TailWidthCert
import Fresh.TailW.threefast.S18C0000

namespace Fresh.TailWidthCert.TailW.threefast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem threefast_slice18 : ∀ t ∈ rootTuples 18, WidthOK 2 17 6 (rootOf t) := by
  have h0 : WSeg (WidthOK 2 17 6) 18 0 495 := wseg_of_chunk (by decide) (by decide) threefast_s18c0000
  exact wslice_of_seg h0 (by decide +kernel)

#print axioms threefast_slice18

end Fresh.TailWidthCert.TailW.threefast
