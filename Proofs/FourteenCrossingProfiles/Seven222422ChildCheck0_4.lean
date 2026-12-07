import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222422

open ThirteenCrossing

def childSeeds0_4 : List (List Nat) := [
  [0, 3, 2, 1, 0, 3, 3, 2, 1, 3],
  [0, 2, 1, 0, 3, 3, 3, 2, 1, 3]
]

def childOrders0_4 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck0_4 : ordersFromReflectedSeeds 6 4 [2,2,2,4,2,2] childSeeds0_4 = childOrders0_4 := by
  decide +kernel

end Jones.FourteenCrossing.Seven222422
