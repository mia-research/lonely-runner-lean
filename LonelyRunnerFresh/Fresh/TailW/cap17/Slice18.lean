import Fresh.TailWidthCert
import Fresh.TailW.cap17.S18C0000

namespace Fresh.TailWidthCert.TailW.cap17
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cap17_slice18 : ∀ t ∈ rootTuples 18, WidthOK 0 17 25 (rootOf t) := by
  have h0 : WSeg (WidthOK 0 17 25) 18 0 495 := wseg_of_chunk (by decide) (by decide) cap17_s18c0000
  exact wslice_of_seg h0 (by decide +kernel)

#print axioms cap17_slice18

end Fresh.TailWidthCert.TailW.cap17
