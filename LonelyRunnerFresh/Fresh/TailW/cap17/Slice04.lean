import Fresh.TailWidthCert
import Fresh.TailW.cap17.S04C0000
import Fresh.TailW.cap17.S04C0001
import Fresh.TailW.cap17.S04C0002
import Fresh.TailW.cap17.S04C0003
import Fresh.TailW.cap17.S04C0004
import Fresh.TailW.cap17.S04C0005
import Fresh.TailW.cap17.S04C0006
import Fresh.TailW.cap17.S04C0007
import Fresh.TailW.cap17.S04C0008

namespace Fresh.TailWidthCert.TailW.cap17
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cap17_slice04 : ∀ t ∈ rootTuples 4, WidthOK 0 17 25 (rootOf t) := by
  have h0 : WSeg (WidthOK 0 17 25) 4 0 300 := wseg_of_chunk (by decide) (by decide) cap17_s04c0000
  have h1 : WSeg (WidthOK 0 17 25) 4 0 1620 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) cap17_s04c0001) rfl
  have h2 : WSeg (WidthOK 0 17 25) 4 0 2553 := wseg_join h1 (wseg_of_chunk (by decide) (by decide) cap17_s04c0002) rfl
  have h3 : WSeg (WidthOK 0 17 25) 4 0 2594 := wseg_join h2 (wseg_of_chunk (by decide) (by decide) cap17_s04c0003) rfl
  have h4 : WSeg (WidthOK 0 17 25) 4 0 4093 := wseg_join h3 (wseg_of_chunk (by decide) (by decide) cap17_s04c0004) rfl
  have h5 : WSeg (WidthOK 0 17 25) 4 0 4556 := wseg_join h4 (wseg_of_chunk (by decide) (by decide) cap17_s04c0005) rfl
  have h6 : WSeg (WidthOK 0 17 25) 4 0 5652 := wseg_join h5 (wseg_of_chunk (by decide) (by decide) cap17_s04c0006) rfl
  have h7 : WSeg (WidthOK 0 17 25) 4 0 11651 := wseg_join h6 (wseg_of_chunk (by decide) (by decide) cap17_s04c0007) rfl
  have h8 : WSeg (WidthOK 0 17 25) 4 0 14950 := wseg_join h7 (wseg_of_chunk (by decide) (by decide) cap17_s04c0008) rfl
  exact wslice_of_seg h8 (by decide +kernel)

#print axioms cap17_slice04

end Fresh.TailWidthCert.TailW.cap17
