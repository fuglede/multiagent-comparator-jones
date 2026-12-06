import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven242222

open ThirteenCrossing

def seeds20 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 1, 1],
  [0, 2, 1, 0, 1, 1, 2, 1],
  [0, 1, 0, 2, 1, 1, 2, 1],
  [0, 1, 0, 1, 2, 1, 2, 1]
]

def orders20 : List (List Nat) := [
  [0, 1, 0, 1, 2, 1, 5, 4, 3, 2, 1, 5, 4, 3],
  [0, 1, 0, 1, 2, 1, 4, 3, 2, 1, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 1, 5, 4, 3, 5, 4],
  [0, 1, 0, 1, 2, 1, 3, 2, 1, 4, 3, 5, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck20 : ordersFromReflectedSeeds 6 3 [2,4,2,2,2,2] seeds20 = orders20 := by
  decide +kernel

end Jones.FourteenCrossing.Seven242222
