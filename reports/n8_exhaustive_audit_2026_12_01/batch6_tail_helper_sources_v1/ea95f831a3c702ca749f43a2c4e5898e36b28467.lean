import Fresh.TailStrip49Compute

namespace Fresh.TailStrip49

set_option maxHeartbeats 0 in
theorem fourPrefix47Checked :
    (List.range' 1 26).all (fun a =>
      checkFirstAtDepth (paddedCappedWidthCover 47 2 16) a 42) = true := by
  native_decide

#print axioms fourPrefix47Checked

end Fresh.TailStrip49
