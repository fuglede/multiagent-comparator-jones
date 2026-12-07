import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223232

open ThirteenCrossing

def childSeeds3_4 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 3, 2, 3]
]

def childOrders3_4 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 4, 3, 2, 5, 4, 3, 4, 5],
  [0, 1, 0, 2, 2, 1, 3, 2, 4, 5, 4, 3, 4, 5],
  [0, 1, 0, 2, 2, 1, 3, 2, 5, 4, 3, 4, 5, 4]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck3_4 : ordersFromReflectedSeeds 6 4 [2,2,3,2,3,2] childSeeds3_4 = childOrders3_4 := by
  decide +kernel

end Jones.FourteenCrossing.Seven223232
