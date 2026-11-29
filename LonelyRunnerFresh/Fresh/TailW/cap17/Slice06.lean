import Fresh.TailWidthCert
import Fresh.TailW.cap17.S06C0000
import Fresh.TailW.cap17.S06C0001
import Fresh.TailW.cap17.S06C0002
import Fresh.TailW.cap17.S06C0003
import Fresh.TailW.cap17.S06C0004
import Fresh.TailW.cap17.S06C0005
import Fresh.TailW.cap17.S06C0006
import Fresh.TailW.cap17.S06C0007
import Fresh.TailW.cap17.S06C0008

namespace Fresh.TailWidthCert.TailW.cap17
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cap17_slice06 : ∀ t ∈ rootTuples 6, WidthOK 0 17 25 (rootOf t) := by
  have h0 : WSeg (WidthOK 0 17 25) 6 0 231 := wseg_of_chunk (by decide) (by decide) cap17_s06c0000
  have h1 : WSeg (WidthOK 0 17 25) 6 0 232 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) cap17_s06c0001) rfl
  have h2 : WSeg (WidthOK 0 17 25) 6 0 251 := wseg_join h1 (wseg_of_chunk (by decide) (by decide) cap17_s06c0002) rfl
  have h3 : WSeg (WidthOK 0 17 25) 6 0 1750 := wseg_join h2 (wseg_of_chunk (by decide) (by decide) cap17_s06c0003) rfl
  have h4 : WSeg (WidthOK 0 17 25) 6 0 1791 := wseg_join h3 (wseg_of_chunk (by decide) (by decide) cap17_s06c0004) rfl
  have h5 : WSeg (WidthOK 0 17 25) 6 0 1981 := wseg_join h4 (wseg_of_chunk (by decide) (by decide) cap17_s06c0005) rfl
  have h6 : WSeg (WidthOK 0 17 25) 6 0 3480 := wseg_join h5 (wseg_of_chunk (by decide) (by decide) cap17_s06c0006) rfl
  have h7 : WSeg (WidthOK 0 17 25) 6 0 9479 := wseg_join h6 (wseg_of_chunk (by decide) (by decide) cap17_s06c0007) rfl
  have h8 : WSeg (WidthOK 0 17 25) 6 0 10626 := wseg_join h7 (wseg_of_chunk (by decide) (by decide) cap17_s06c0008) rfl
  exact wslice_of_seg h8 (by decide +kernel)

#print axioms cap17_slice06

end Fresh.TailWidthCert.TailW.cap17
