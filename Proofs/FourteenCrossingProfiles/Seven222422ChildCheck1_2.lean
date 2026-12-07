import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222422

open ThirteenCrossing

def childSeeds1_2 : List (List Nat) := [
  [0, 1, 0, 3, 2, 1, 3, 3, 3, 2],
  [0, 1, 0, 3, 3, 2, 1, 3, 2, 3]
]

def childOrders1_2 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck1_2 : ordersFromReflectedSeeds 6 4 [2,2,2,4,2,2] childSeeds1_2 = childOrders1_2 := by
  decide +kernel

end Jones.FourteenCrossing.Seven222422
