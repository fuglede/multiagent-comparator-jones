import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven242222

open ThirteenCrossing

def seeds16 : List (List Nat) := [
  [0, 1, 1, 0, 2, 1, 1, 2],
  [0, 1, 1, 0, 1, 2, 1, 2],
  [0, 2, 1, 0, 2, 1, 1, 1],
  [0, 2, 1, 0, 1, 2, 1, 1]
]

def orders16 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck16 : ordersFromReflectedSeeds 6 3 [2,4,2,2,2,2] seeds16 = orders16 := by
  decide +kernel

end Jones.FourteenCrossing.Seven242222
