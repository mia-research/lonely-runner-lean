import Fresh.TailWidthCert
import Fresh.TailW.cap17.S05C0000
import Fresh.TailW.cap17.S05C0001
import Fresh.TailW.cap17.S05C0002
import Fresh.TailW.cap17.S05C0003
import Fresh.TailW.cap17.S05C0004
import Fresh.TailW.cap17.S05C0005

namespace Fresh.TailWidthCert.TailW.cap17
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cap17_slice05 : ∀ t ∈ rootTuples 5, WidthOK 0 17 25 (rootOf t) := by
  have h0 : WSeg (WidthOK 0 17 25) 5 0 1020 := wseg_of_chunk (by decide) (by decide) cap17_s05c0000
  have h1 : WSeg (WidthOK 0 17 25) 5 0 2045 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) cap17_s05c0001) rfl
  have h2 : WSeg (WidthOK 0 17 25) 5 0 2115 := wseg_join h1 (wseg_of_chunk (by decide) (by decide) cap17_s05c0002) rfl
  have h3 : WSeg (WidthOK 0 17 25) 5 0 2962 := wseg_join h2 (wseg_of_chunk (by decide) (by decide) cap17_s05c0003) rfl
  have h4 : WSeg (WidthOK 0 17 25) 5 0 8961 := wseg_join h3 (wseg_of_chunk (by decide) (by decide) cap17_s05c0004) rfl
  have h5 : WSeg (WidthOK 0 17 25) 5 0 12650 := wseg_join h4 (wseg_of_chunk (by decide) (by decide) cap17_s05c0005) rfl
  exact wslice_of_seg h5 (by decide +kernel)

#print axioms cap17_slice05

end Fresh.TailWidthCert.TailW.cap17
