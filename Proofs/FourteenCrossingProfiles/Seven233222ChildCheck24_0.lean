import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven233222

open ThirteenCrossing

def childSeeds24_0 : List (List Nat) := [
  [0, 1, 0, 3, 2, 1, 3, 2, 1, 2],
  [0, 1, 0, 3, 2, 1, 2, 1, 3, 2],
  [0, 1, 0, 2, 1, 3, 2, 1, 3, 2]
]

def childOrders24_0 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck24_0 : ordersFromReflectedSeeds 6 4 [2,3,3,2,2,2] childSeeds24_0 = childOrders24_0 := by
  decide +kernel

end Jones.FourteenCrossing.Seven233222
