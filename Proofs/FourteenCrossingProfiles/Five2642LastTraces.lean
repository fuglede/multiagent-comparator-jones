import Proofs.ThirteenCrossingOrderCover

/-! The checked last adjacent traces for the 2, 6, 4, 2 profile. -/

namespace Jones.FourteenCrossing.Five2642

open ThirteenCrossing

private def lastTraces : List (List Bool) := [
  [true, false, true, false, false, false],
  [true, false, false, true, false, false],
  [false, true, false, true, false, false],
  [true, false, false, false, true, false],
  [false, true, false, false, true, false],
  [false, false, true, false, true, false],
  [false, true, false, false, false, true],
  [false, false, true, false, false, true],
  [false, false, false, true, false, true]
]

set_option maxHeartbeats 6000000 in
theorem lastTraces_eq : lastProjectionTraces 4 [2,6,4,2] = lastTraces := by decide +kernel

end Jones.FourteenCrossing.Five2642
