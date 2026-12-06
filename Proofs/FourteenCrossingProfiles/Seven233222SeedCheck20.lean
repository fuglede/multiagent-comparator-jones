import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven233222

open ThirteenCrossing

def seeds20 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 2, 1],
  [0, 2, 1, 0, 2, 1, 1, 2],
  [0, 1, 0, 2, 2, 1, 1, 2],
  [0, 2, 1, 0, 1, 2, 1, 2]
]

def orders20 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck20 : ordersFromReflectedSeeds 6 3 [2,3,3,2,2,2] seeds20 = orders20 := by
  decide +kernel

end Jones.FourteenCrossing.Seven233222
