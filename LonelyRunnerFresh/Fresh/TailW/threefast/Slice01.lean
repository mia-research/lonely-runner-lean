import Fresh.TailWidthCert
import Fresh.TailW.threefast.S01C0000
import Fresh.TailW.threefast.S01C0001
import Fresh.TailW.threefast.S01C0002
import Fresh.TailW.threefast.S01C0003
import Fresh.TailW.threefast.S01C0004
import Fresh.TailW.threefast.S01C0005
import Fresh.TailW.threefast.S01C0006

namespace Fresh.TailWidthCert.TailW.threefast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem threefast_slice01 : ∀ t ∈ rootTuples 1, WidthOK 2 17 6 (rootOf t) := by
  have h0 : WSeg (WidthOK 2 17 6) 1 0 640 := wseg_of_chunk (by decide) (by decide) threefast_s01c0000
  have h1 : WSeg (WidthOK 2 17 6) 1 0 1526 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) threefast_s01c0001) rfl
  have h2 : WSeg (WidthOK 2 17 6) 1 0 3025 := wseg_join h1 (wseg_of_chunk (by decide) (by decide) threefast_s01c0002) rfl
  have h3 : WSeg (WidthOK 2 17 6) 1 0 9024 := wseg_join h2 (wseg_of_chunk (by decide) (by decide) threefast_s01c0003) rfl
  have h4 : WSeg (WidthOK 2 17 6) 1 0 15023 := wseg_join h3 (wseg_of_chunk (by decide) (by decide) threefast_s01c0004) rfl
  have h5 : WSeg (WidthOK 2 17 6) 1 0 21022 := wseg_join h4 (wseg_of_chunk (by decide) (by decide) threefast_s01c0005) rfl
  have h6 : WSeg (WidthOK 2 17 6) 1 0 23751 := wseg_join h5 (wseg_of_chunk (by decide) (by decide) threefast_s01c0006) rfl
  exact wslice_of_seg h6 (by decide +kernel)

#print axioms threefast_slice01

end Fresh.TailWidthCert.TailW.threefast
