import Fresh.TailWidthCert
import Fresh.TailW.twofast.S10C0000

namespace Fresh.TailWidthCert.TailW.twofast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twofast_slice10 : ∀ t ∈ rootTuples 10, WidthOK 1 17 10 (rootOf t) := by
  have h0 : WSeg (WidthOK 1 17 10) 10 0 4845 := wseg_of_chunk (by decide) (by decide) twofast_s10c0000
  exact wslice_of_seg h0 (by decide +kernel)

#print axioms twofast_slice10

end Fresh.TailWidthCert.TailW.twofast
