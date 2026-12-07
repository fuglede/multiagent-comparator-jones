import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223322

open ThirteenCrossing

def childSeeds1_8 : List (List Nat) := [
  [0, 2, 1, 0, 3, 3, 2, 2, 1, 3],
  [0, 3, 2, 1, 0, 2, 3, 2, 1, 3]
]

def childOrders1_8 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck1_8 : ordersFromReflectedSeeds 6 4 [2,2,3,3,2,2] childSeeds1_8 = childOrders1_8 := by
  decide +kernel

end Jones.FourteenCrossing.Seven223322
