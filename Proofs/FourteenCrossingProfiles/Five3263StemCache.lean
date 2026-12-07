import Proofs.ThirteenCrossingOrderCover

/-! The checked three-generator stems for the `[3,2,6,3]` profile. -/

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

private def stemTable : List (List Nat) := [
  [0, 0, 2, 2, 2, 2, 2, 1, 0, 2, 1],
  [0, 0, 2, 2, 2, 2, 1, 0, 2, 2, 1],
  [0, 0, 2, 2, 2, 1, 0, 2, 2, 2, 1],
  [0, 0, 2, 2, 1, 0, 2, 2, 2, 2, 1],
  [0, 0, 2, 1, 0, 2, 2, 2, 2, 2, 1],
  [0, 0, 2, 2, 2, 2, 1, 0, 2, 1, 2],
  [0, 0, 2, 2, 2, 1, 0, 2, 2, 1, 2],
  [0, 0, 2, 2, 1, 0, 2, 2, 2, 1, 2],
  [0, 0, 2, 1, 0, 2, 2, 2, 2, 1, 2],
  [0, 0, 1, 0, 2, 2, 2, 2, 2, 1, 2],
  [0, 0, 2, 2, 2, 1, 0, 2, 1, 2, 2],
  [0, 0, 2, 2, 1, 0, 2, 2, 1, 2, 2],
  [0, 0, 2, 1, 0, 2, 2, 2, 1, 2, 2],
  [0, 0, 1, 0, 2, 2, 2, 2, 1, 2, 2],
  [0, 0, 2, 2, 1, 0, 2, 1, 2, 2, 2],
  [0, 0, 2, 1, 0, 2, 2, 1, 2, 2, 2],
  [0, 0, 1, 0, 2, 2, 2, 1, 2, 2, 2],
  [0, 0, 2, 1, 0, 2, 1, 2, 2, 2, 2],
  [0, 0, 1, 0, 2, 2, 1, 2, 2, 2, 2],
  [0, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemTable_eq : maximalRunSeedsFromTwo [3,2,6,3] 3 = stemTable := by decide +kernel

end Jones.FourteenCrossing.Five3263
