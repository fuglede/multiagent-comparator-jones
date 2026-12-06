import Proofs.ThirteenCrossingOrderCover

/-! The checked last adjacent traces for the 2, 3, 7, 2 profile. -/

namespace Jones.FourteenCrossing.Five2372

open ThirteenCrossing

private def lastTraces : List (List Bool) := [
  [true, false, true, false, false, false, false, false, false],
  [true, false, false, true, false, false, false, false, false],
  [false, true, false, true, false, false, false, false, false],
  [true, false, false, false, true, false, false, false, false],
  [false, true, false, false, true, false, false, false, false],
  [false, false, true, false, true, false, false, false, false],
  [true, false, false, false, false, true, false, false, false],
  [false, true, false, false, false, true, false, false, false],
  [false, false, true, false, false, true, false, false, false],
  [false, false, false, true, false, true, false, false, false],
  [true, false, false, false, false, false, true, false, false],
  [false, true, false, false, false, false, true, false, false],
  [false, false, true, false, false, false, true, false, false],
  [false, false, false, true, false, false, true, false, false],
  [false, false, false, false, true, false, true, false, false],
  [true, false, false, false, false, false, false, true, false],
  [false, true, false, false, false, false, false, true, false],
  [false, false, true, false, false, false, false, true, false],
  [false, false, false, true, false, false, false, true, false],
  [false, false, false, false, true, false, false, true, false],
  [false, false, false, false, false, true, false, true, false],
  [false, true, false, false, false, false, false, false, true],
  [false, false, true, false, false, false, false, false, true],
  [false, false, false, true, false, false, false, false, true],
  [false, false, false, false, true, false, false, false, true],
  [false, false, false, false, false, true, false, false, true],
  [false, false, false, false, false, false, true, false, true]
]

set_option maxHeartbeats 6000000 in
theorem lastTraces_eq : lastProjectionTraces 4 [2,3,7,2] = lastTraces := by decide +kernel

end Jones.FourteenCrossing.Five2372
