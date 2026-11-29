import Fresh.TailWidthCert
import Fresh.TailW.cap17.Slice01
import Fresh.TailW.cap17.Slice02
import Fresh.TailW.cap17.Slice03
import Fresh.TailW.cap17.Slice04
import Fresh.TailW.cap17.Slice05
import Fresh.TailW.cap17.Slice06
import Fresh.TailW.cap17.Slice07
import Fresh.TailW.cap17.Slice08
import Fresh.TailW.cap17.Slice09
import Fresh.TailW.cap17.Slice10
import Fresh.TailW.cap17.Slice11
import Fresh.TailW.cap17.Slice12
import Fresh.TailW.cap17.Slice13
import Fresh.TailW.cap17.Slice14
import Fresh.TailW.cap17.Slice15
import Fresh.TailW.cap17.Slice16
import Fresh.TailW.cap17.Slice17
import Fresh.TailW.cap17.Slice18
import Fresh.TailW.cap17.Slice19
import Fresh.TailW.cap17.Slice20
import Fresh.TailW.cap17.Slice21
import Fresh.TailW.cap17.Slice22
import Fresh.TailW.cap17.Slice23
import Fresh.TailW.cap17.Slice24
import Fresh.TailW.cap17.Slice25
import Fresh.TailW.cap17.Slice26
import Fresh.TailW.twofast.Slice01
import Fresh.TailW.twofast.Slice02
import Fresh.TailW.twofast.Slice03
import Fresh.TailW.twofast.Slice04
import Fresh.TailW.twofast.Slice05
import Fresh.TailW.twofast.Slice06
import Fresh.TailW.twofast.Slice07
import Fresh.TailW.twofast.Slice08
import Fresh.TailW.twofast.Slice09
import Fresh.TailW.twofast.Slice10
import Fresh.TailW.twofast.Slice11
import Fresh.TailW.twofast.Slice12
import Fresh.TailW.twofast.Slice13
import Fresh.TailW.twofast.Slice14
import Fresh.TailW.twofast.Slice15
import Fresh.TailW.twofast.Slice16
import Fresh.TailW.twofast.Slice17
import Fresh.TailW.twofast.Slice18
import Fresh.TailW.twofast.Slice19
import Fresh.TailW.twofast.Slice20
import Fresh.TailW.twofast.Slice21
import Fresh.TailW.twofast.Slice22
import Fresh.TailW.twofast.Slice23
import Fresh.TailW.twofast.Slice24
import Fresh.TailW.twofast.Slice25
import Fresh.TailW.twofast.Slice26
import Fresh.TailW.threefast.Slice01
import Fresh.TailW.threefast.Slice02
import Fresh.TailW.threefast.Slice03
import Fresh.TailW.threefast.Slice04
import Fresh.TailW.threefast.Slice05
import Fresh.TailW.threefast.Slice06
import Fresh.TailW.threefast.Slice07
import Fresh.TailW.threefast.Slice08
import Fresh.TailW.threefast.Slice09
import Fresh.TailW.threefast.Slice10
import Fresh.TailW.threefast.Slice11
import Fresh.TailW.threefast.Slice12
import Fresh.TailW.threefast.Slice13
import Fresh.TailW.threefast.Slice14
import Fresh.TailW.threefast.Slice15
import Fresh.TailW.threefast.Slice16
import Fresh.TailW.threefast.Slice17
import Fresh.TailW.threefast.Slice18
import Fresh.TailW.threefast.Slice19
import Fresh.TailW.threefast.Slice20
import Fresh.TailW.threefast.Slice21
import Fresh.TailW.threefast.Slice22
import Fresh.TailW.threefast.Slice23
import Fresh.TailW.threefast.Slice24
import Fresh.TailW.threefast.Slice25
import Fresh.TailW.threefast.Slice26

/-!
E984 three-check gate: one complete run over the 78 assembled slices of the cap17,
twofast and threefast checks (cap51's slices are a separate batch).  Gate: every
`depends on axioms` line must be inside [propext, Classical.choice, Quot.sound].
-/

open Fresh.TailWidthCert.TailW.cap17 Fresh.TailWidthCert.TailW.twofast
  Fresh.TailWidthCert.TailW.threefast

#print axioms cap17_slice01
#print axioms cap17_slice02
#print axioms cap17_slice03
#print axioms cap17_slice04
#print axioms cap17_slice05
#print axioms cap17_slice06
#print axioms cap17_slice07
#print axioms cap17_slice08
#print axioms cap17_slice09
#print axioms cap17_slice10
#print axioms cap17_slice11
#print axioms cap17_slice12
#print axioms cap17_slice13
#print axioms cap17_slice14
#print axioms cap17_slice15
#print axioms cap17_slice16
#print axioms cap17_slice17
#print axioms cap17_slice18
#print axioms cap17_slice19
#print axioms cap17_slice20
#print axioms cap17_slice21
#print axioms cap17_slice22
#print axioms cap17_slice23
#print axioms cap17_slice24
#print axioms cap17_slice25
#print axioms cap17_slice26
#print axioms twofast_slice01
#print axioms twofast_slice02
#print axioms twofast_slice03
#print axioms twofast_slice04
#print axioms twofast_slice05
#print axioms twofast_slice06
#print axioms twofast_slice07
#print axioms twofast_slice08
#print axioms twofast_slice09
#print axioms twofast_slice10
#print axioms twofast_slice11
#print axioms twofast_slice12
#print axioms twofast_slice13
#print axioms twofast_slice14
#print axioms twofast_slice15
#print axioms twofast_slice16
#print axioms twofast_slice17
#print axioms twofast_slice18
#print axioms twofast_slice19
#print axioms twofast_slice20
#print axioms twofast_slice21
#print axioms twofast_slice22
#print axioms twofast_slice23
#print axioms twofast_slice24
#print axioms twofast_slice25
#print axioms twofast_slice26
#print axioms threefast_slice01
#print axioms threefast_slice02
#print axioms threefast_slice03
#print axioms threefast_slice04
#print axioms threefast_slice05
#print axioms threefast_slice06
#print axioms threefast_slice07
#print axioms threefast_slice08
#print axioms threefast_slice09
#print axioms threefast_slice10
#print axioms threefast_slice11
#print axioms threefast_slice12
#print axioms threefast_slice13
#print axioms threefast_slice14
#print axioms threefast_slice15
#print axioms threefast_slice16
#print axioms threefast_slice17
#print axioms threefast_slice18
#print axioms threefast_slice19
#print axioms threefast_slice20
#print axioms threefast_slice21
#print axioms threefast_slice22
#print axioms threefast_slice23
#print axioms threefast_slice24
#print axioms threefast_slice25
#print axioms threefast_slice26
