import Fresh.TailWidthCert
import Fresh.TailW.threefast.S02C0000
import Fresh.TailW.threefast.S02C0001
import Fresh.TailW.threefast.S02C0002
import Fresh.TailW.threefast.S02C0003

namespace Fresh.TailWidthCert.TailW.threefast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem threefast_slice02 : ∀ t ∈ rootTuples 2, WidthOK 2 17 6 (rootOf t) := by
  have h0 : WSeg (WidthOK 2 17 6) 2 0 5999 := wseg_of_chunk (by decide) (by decide) threefast_s02c0000
  have h1 : WSeg (WidthOK 2 17 6) 2 0 11998 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) threefast_s02c0001) rfl
  have h2 : WSeg (WidthOK 2 17 6) 2 0 17997 := wseg_join h1 (wseg_of_chunk (by decide) (by decide) threefast_s02c0002) rfl
  have h3 : WSeg (WidthOK 2 17 6) 2 0 20475 := wseg_join h2 (wseg_of_chunk (by decide) (by decide) threefast_s02c0003) rfl
  exact wslice_of_seg h3 (by decide +kernel)

#print axioms threefast_slice02

end Fresh.TailWidthCert.TailW.threefast
