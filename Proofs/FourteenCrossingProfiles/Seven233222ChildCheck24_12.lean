import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven233222

open ThirteenCrossing

def childSeeds24_12 : List (List Nat) := [
  [0, 1, 0, 2, 1, 1, 3, 2, 3, 2],
  [0, 1, 0, 2, 1, 1, 3, 2, 2, 3],
  [0, 1, 0, 2, 1, 1, 2, 3, 2, 3]
]

def childOrders24_12 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck24_12 : ordersFromReflectedSeeds 6 4 [2,3,3,2,2,2] childSeeds24_12 = childOrders24_12 := by
  decide +kernel

end Jones.FourteenCrossing.Seven233222
