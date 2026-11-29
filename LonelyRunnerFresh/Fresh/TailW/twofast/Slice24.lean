import Fresh.TailWidthCert
import Fresh.TailW.twofast.S24C0000

namespace Fresh.TailWidthCert.TailW.twofast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twofast_slice24 : ∀ t ∈ rootTuples 24, WidthOK 1 17 10 (rootOf t) := by
  have h0 : WSeg (WidthOK 1 17 10) 24 0 15 := wseg_of_chunk (by decide) (by decide) twofast_s24c0000
  exact wslice_of_seg h0 (by decide +kernel)

#print axioms twofast_slice24

end Fresh.TailWidthCert.TailW.twofast
