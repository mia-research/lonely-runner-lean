import Fresh.TailWidthCert
import Fresh.TailW.twofast.S13C0000

namespace Fresh.TailWidthCert.TailW.twofast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twofast_slice13 : ∀ t ∈ rootTuples 13, WidthOK 1 17 10 (rootOf t) := by
  have h0 : WSeg (WidthOK 1 17 10) 13 0 2380 := wseg_of_chunk (by decide) (by decide) twofast_s13c0000
  exact wslice_of_seg h0 (by decide +kernel)

#print axioms twofast_slice13

end Fresh.TailWidthCert.TailW.twofast
