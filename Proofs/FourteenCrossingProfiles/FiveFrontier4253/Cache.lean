import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Inputs

namespace Jones.FourteenCrossing.FiveFrontier4253

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def cachedStems : List (List Nat) := [
  [0, 0, 2, 2, 2, 2, 1, 0, 0, 2, 1],
  [0, 0, 2, 2, 2, 1, 0, 0, 2, 2, 1],
  [0, 0, 2, 2, 1, 0, 0, 2, 2, 2, 1],
  [0, 0, 2, 1, 0, 0, 2, 2, 2, 2, 1],
  [0, 0, 2, 2, 2, 1, 0, 0, 2, 1, 2],
  [0, 0, 2, 2, 1, 0, 0, 2, 2, 1, 2],
  [0, 0, 2, 1, 0, 0, 2, 2, 2, 1, 2],
  [0, 0, 1, 0, 0, 2, 2, 2, 2, 1, 2],
  [0, 0, 2, 2, 1, 0, 0, 2, 1, 2, 2],
  [0, 0, 2, 1, 0, 0, 2, 2, 1, 2, 2],
  [0, 0, 1, 0, 0, 2, 2, 2, 1, 2, 2],
  [0, 0, 2, 1, 0, 0, 2, 1, 2, 2, 2],
  [0, 0, 1, 0, 0, 2, 2, 1, 2, 2, 2],
  [0, 0, 1, 0, 0, 2, 1, 2, 2, 2, 2],
  [0, 0, 0, 2, 2, 2, 2, 1, 0, 2, 1],
  [0, 0, 0, 2, 2, 2, 1, 0, 2, 2, 1],
  [0, 0, 0, 2, 2, 1, 0, 2, 2, 2, 1],
  [0, 0, 0, 2, 1, 0, 2, 2, 2, 2, 1],
  [0, 0, 0, 2, 2, 2, 1, 0, 2, 1, 2],
  [0, 0, 0, 2, 2, 1, 0, 2, 2, 1, 2],
  [0, 0, 0, 2, 1, 0, 2, 2, 2, 1, 2],
  [0, 0, 0, 1, 0, 2, 2, 2, 2, 1, 2],
  [0, 0, 0, 2, 2, 1, 0, 2, 1, 2, 2],
  [0, 0, 0, 2, 1, 0, 2, 2, 1, 2, 2],
  [0, 0, 0, 1, 0, 2, 2, 2, 1, 2, 2],
  [0, 0, 0, 2, 1, 0, 2, 1, 2, 2, 2],
  [0, 0, 0, 1, 0, 2, 2, 1, 2, 2, 2],
  [0, 0, 0, 1, 0, 2, 1, 2, 2, 2, 2]
]

def cachedTraces : List (List Bool) := [
  [true, true, false, true, false, false, false, false],
  [true, false, true, true, false, false, false, false],
  [true, true, false, false, true, false, false, false],
  [true, false, true, false, true, false, false, false],
  [false, true, true, false, true, false, false, false],
  [true, false, false, true, true, false, false, false],
  [false, true, false, true, true, false, false, false],
  [true, true, false, false, false, true, false, false],
  [true, false, true, false, false, true, false, false],
  [false, true, true, false, false, true, false, false],
  [true, false, false, true, false, true, false, false],
  [false, true, false, true, false, true, false, false],
  [false, false, true, true, false, true, false, false],
  [true, false, false, false, true, true, false, false],
  [false, true, false, false, true, true, false, false],
  [false, false, true, false, true, true, false, false],
  [true, true, false, false, false, false, true, false],
  [true, false, true, false, false, false, true, false],
  [false, true, true, false, false, false, true, false],
  [true, false, false, true, false, false, true, false],
  [false, true, false, true, false, false, true, false],
  [false, false, true, true, false, false, true, false],
  [true, false, false, false, true, false, true, false],
  [false, true, false, false, true, false, true, false],
  [false, false, true, false, true, false, true, false],
  [false, false, false, true, true, false, true, false],
  [true, false, false, false, false, true, true, false],
  [false, true, false, false, false, true, true, false],
  [false, false, true, false, false, true, true, false],
  [false, false, false, true, false, true, true, false],
  [true, false, true, false, false, false, false, true],
  [false, true, true, false, false, false, false, true],
  [true, false, false, true, false, false, false, true],
  [false, true, false, true, false, false, false, true],
  [false, false, true, true, false, false, false, true],
  [true, false, false, false, true, false, false, true],
  [false, true, false, false, true, false, false, true],
  [false, false, true, false, true, false, false, true],
  [false, false, false, true, true, false, false, true],
  [true, false, false, false, false, true, false, true],
  [false, true, false, false, false, true, false, true],
  [false, false, true, false, false, true, false, true],
  [false, false, false, true, false, true, false, true],
  [false, false, false, false, true, true, false, true],
  [false, true, false, false, false, false, true, true],
  [false, false, true, false, false, false, true, true],
  [false, false, false, true, false, false, true, true],
  [false, false, false, false, true, false, true, true]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cachedStems_eq : maximalRunSeedsFromTwo profile 3 = cachedStems := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cachedTraces_eq : lastProjectionTraces 4 profile = cachedTraces := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4253
