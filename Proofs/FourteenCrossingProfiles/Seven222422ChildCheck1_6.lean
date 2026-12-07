import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222422

open ThirteenCrossing

def childSeeds1_6 : List (List Nat) := [
  [0, 1, 0, 3, 2, 1, 3, 2, 3, 3],
  [0, 1, 0, 2, 1, 3, 3, 2, 3, 3]
]

def childOrders1_6 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck1_6 : ordersFromReflectedSeeds 6 4 [2,2,2,4,2,2] childSeeds1_6 = childOrders1_6 := by
  decide +kernel

end Jones.FourteenCrossing.Seven222422
