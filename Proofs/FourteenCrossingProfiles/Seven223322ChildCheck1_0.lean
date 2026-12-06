import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223322

open ThirteenCrossing

def childSeeds1_0 : List (List Nat) := [
  [0, 3, 3, 2, 1, 0, 3, 2, 2, 1],
  [0, 3, 2, 1, 0, 3, 3, 2, 2, 1]
]

def childOrders1_0 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck1_0 : ordersFromReflectedSeeds 6 4 [2,2,3,3,2,2] childSeeds1_0 = childOrders1_0 := by
  decide +kernel

end Jones.FourteenCrossing.Seven223322
