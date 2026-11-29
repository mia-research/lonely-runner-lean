import Fresh.TailWidthCert
import Fresh.TailW.twofast.S01C0000
import Fresh.TailW.twofast.S01C0001
import Fresh.TailW.twofast.S01C0002
import Fresh.TailW.twofast.S01C0003
import Fresh.TailW.twofast.S01C0004
import Fresh.TailW.twofast.S01C0005
import Fresh.TailW.twofast.S01C0006
import Fresh.TailW.twofast.S01C0007
import Fresh.TailW.twofast.S01C0008
import Fresh.TailW.twofast.S01C0009
import Fresh.TailW.twofast.S01C0010
import Fresh.TailW.twofast.S01C0011
import Fresh.TailW.twofast.S01C0012
import Fresh.TailW.twofast.S01C0013
import Fresh.TailW.twofast.S01C0014
import Fresh.TailW.twofast.S01C0015
import Fresh.TailW.twofast.S01C0016
import Fresh.TailW.twofast.S01C0017
import Fresh.TailW.twofast.S01C0018
import Fresh.TailW.twofast.S01C0019
import Fresh.TailW.twofast.S01C0020
import Fresh.TailW.twofast.S01C0021
import Fresh.TailW.twofast.S01C0022
import Fresh.TailW.twofast.S01C0023
import Fresh.TailW.twofast.S01C0024
import Fresh.TailW.twofast.S01C0025
import Fresh.TailW.twofast.S01C0026
import Fresh.TailW.twofast.S01C0027

namespace Fresh.TailWidthCert.TailW.twofast
open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twofast_slice01 : ∀ t ∈ rootTuples 1, WidthOK 1 17 10 (rootOf t) := by
  have h0 : WSeg (WidthOK 1 17 10) 1 0 356 := wseg_of_chunk (by decide) (by decide) twofast_s01c0000
  have h1 : WSeg (WidthOK 1 17 10) 1 0 405 := wseg_join h0 (wseg_of_chunk (by decide) (by decide) twofast_s01c0001) rfl
  have h2 : WSeg (WidthOK 1 17 10) 1 0 703 := wseg_join h1 (wseg_of_chunk (by decide) (by decide) twofast_s01c0002) rfl
  have h3 : WSeg (WidthOK 1 17 10) 1 0 1000 := wseg_join h2 (wseg_of_chunk (by decide) (by decide) twofast_s01c0003) rfl
  have h4 : WSeg (WidthOK 1 17 10) 1 0 1506 := wseg_join h3 (wseg_of_chunk (by decide) (by decide) twofast_s01c0004) rfl
  have h5 : WSeg (WidthOK 1 17 10) 1 0 1737 := wseg_join h4 (wseg_of_chunk (by decide) (by decide) twofast_s01c0005) rfl
  have h6 : WSeg (WidthOK 1 17 10) 1 0 3236 := wseg_join h5 (wseg_of_chunk (by decide) (by decide) twofast_s01c0006) rfl
  have h7 : WSeg (WidthOK 1 17 10) 1 0 3327 := wseg_join h6 (wseg_of_chunk (by decide) (by decide) twofast_s01c0007) rfl
  have h8 : WSeg (WidthOK 1 17 10) 1 0 3604 := wseg_join h7 (wseg_of_chunk (by decide) (by decide) twofast_s01c0008) rfl
  have h9 : WSeg (WidthOK 1 17 10) 1 0 3649 := wseg_join h8 (wseg_of_chunk (by decide) (by decide) twofast_s01c0009) rfl
  have h10 : WSeg (WidthOK 1 17 10) 1 0 3692 := wseg_join h9 (wseg_of_chunk (by decide) (by decide) twofast_s01c0010) rfl
  have h11 : WSeg (WidthOK 1 17 10) 1 0 4108 := wseg_join h10 (wseg_of_chunk (by decide) (by decide) twofast_s01c0011) rfl
  have h12 : WSeg (WidthOK 1 17 10) 1 0 4467 := wseg_join h11 (wseg_of_chunk (by decide) (by decide) twofast_s01c0012) rfl
  have h13 : WSeg (WidthOK 1 17 10) 1 0 5966 := wseg_join h12 (wseg_of_chunk (by decide) (by decide) twofast_s01c0013) rfl
  have h14 : WSeg (WidthOK 1 17 10) 1 0 6271 := wseg_join h13 (wseg_of_chunk (by decide) (by decide) twofast_s01c0014) rfl
  have h15 : WSeg (WidthOK 1 17 10) 1 0 6526 := wseg_join h14 (wseg_of_chunk (by decide) (by decide) twofast_s01c0015) rfl
  have h16 : WSeg (WidthOK 1 17 10) 1 0 6801 := wseg_join h15 (wseg_of_chunk (by decide) (by decide) twofast_s01c0016) rfl
  have h17 : WSeg (WidthOK 1 17 10) 1 0 7262 := wseg_join h16 (wseg_of_chunk (by decide) (by decide) twofast_s01c0017) rfl
  have h18 : WSeg (WidthOK 1 17 10) 1 0 8761 := wseg_join h17 (wseg_of_chunk (by decide) (by decide) twofast_s01c0018) rfl
  have h19 : WSeg (WidthOK 1 17 10) 1 0 9352 := wseg_join h18 (wseg_of_chunk (by decide) (by decide) twofast_s01c0019) rfl
  have h20 : WSeg (WidthOK 1 17 10) 1 0 10851 := wseg_join h19 (wseg_of_chunk (by decide) (by decide) twofast_s01c0020) rfl
  have h21 : WSeg (WidthOK 1 17 10) 1 0 11660 := wseg_join h20 (wseg_of_chunk (by decide) (by decide) twofast_s01c0021) rfl
  have h22 : WSeg (WidthOK 1 17 10) 1 0 13147 := wseg_join h21 (wseg_of_chunk (by decide) (by decide) twofast_s01c0022) rfl
  have h23 : WSeg (WidthOK 1 17 10) 1 0 13376 := wseg_join h22 (wseg_of_chunk (by decide) (by decide) twofast_s01c0023) rfl
  have h24 : WSeg (WidthOK 1 17 10) 1 0 14875 := wseg_join h23 (wseg_of_chunk (by decide) (by decide) twofast_s01c0024) rfl
  have h25 : WSeg (WidthOK 1 17 10) 1 0 16374 := wseg_join h24 (wseg_of_chunk (by decide) (by decide) twofast_s01c0025) rfl
  have h26 : WSeg (WidthOK 1 17 10) 1 0 22373 := wseg_join h25 (wseg_of_chunk (by decide) (by decide) twofast_s01c0026) rfl
  have h27 : WSeg (WidthOK 1 17 10) 1 0 23751 := wseg_join h26 (wseg_of_chunk (by decide) (by decide) twofast_s01c0027) rfl
  exact wslice_of_seg h27 (by decide +kernel)

#print axioms twofast_slice01

end Fresh.TailWidthCert.TailW.twofast
