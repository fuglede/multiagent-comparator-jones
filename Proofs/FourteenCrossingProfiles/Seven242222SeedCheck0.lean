import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven242222

open ThirteenCrossing

def seeds0 : List (List Nat) := [
  [0, 2, 1, 2, 1, 1, 0, 1],
  [0, 2, 1, 1, 2, 1, 0, 1],
  [0, 1, 2, 1, 2, 1, 0, 1],
  [0, 2, 1, 1, 1, 0, 2, 1]
]

def orders0 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck0 : ordersFromReflectedSeeds 6 3 [2,4,2,2,2,2] seeds0 = orders0 := by
  decide +kernel

end Jones.FourteenCrossing.Seven242222
