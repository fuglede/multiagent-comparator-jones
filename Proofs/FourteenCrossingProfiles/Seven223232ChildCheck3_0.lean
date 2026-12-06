import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223232

open ThirteenCrossing

def childSeeds3_0 : List (List Nat) := [
  [0, 1, 0, 3, 2, 3, 2, 1, 2],
  [0, 1, 0, 3, 2, 2, 1, 3, 2]
]

def childOrders3_0 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck3_0 : ordersFromReflectedSeeds 6 4 [2,2,3,2,3,2] childSeeds3_0 = childOrders3_0 := by
  decide +kernel

end Jones.FourteenCrossing.Seven223232
