import Fresh.TailPrefixCompute

namespace Fresh.TailStrip49

set_option maxHeartbeats 0 in
theorem prefix112Checked : checkPrefix 112 1024 42 = true := by
  rw [← checkPrefixParallel_eq]
  native_decide

#print axioms prefix112Checked

end Fresh.TailStrip49
