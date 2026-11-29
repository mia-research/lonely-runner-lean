import Fresh.TailWidthCert
import Fresh.TailW.twofast.S04C0000
import Fresh.TailW.twofast.S04C0001
import Fresh.TailW.twofast.S04C0002

namespace Fresh.TailWidthCert.TailW.twofast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twofast_slice04 : ∀ t ∈ rootTuples 4, WidthOK 1 17 10 (rootOf t) := by
  have h0 : WSeg (WidthOK 1 17 10) 4 0 5999 := wseg_of_chunk (by decide) (by decide) twofast_s04c0000
  have h1 : WSeg (WidthOK 1 17 10) 4 0 11998 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) twofast_s04c0001) rfl
  have h2 : WSeg (WidthOK 1 17 10) 4 0 14950 := wseg_join h1 (wseg_of_chunk (by decide) (by decide) twofast_s04c0002) rfl
  exact wslice_of_seg h2 (by decide +kernel)

#print axioms twofast_slice04

end Fresh.TailWidthCert.TailW.twofast
