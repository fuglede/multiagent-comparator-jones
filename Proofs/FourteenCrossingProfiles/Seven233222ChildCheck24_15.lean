import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven233222

open ThirteenCrossing

def childSeeds24_15 : List (List Nat) := [
  [0, 1, 0, 1, 3, 2, 1, 3, 2, 2],
  [0, 1, 0, 1, 3, 2, 1, 2, 3, 2],
  [0, 1, 0, 1, 2, 1, 3, 2, 3, 2]
]

def childOrders24_15 : List (List Nat) := [
  [0, 1, 0, 1, 5, 4, 3, 2, 1, 2, 5, 4, 3, 2],
  [0, 1, 0, 1, 4, 3, 2, 1, 2, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 3, 2, 1, 2, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 1, 3, 2, 1, 2, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 5, 4, 3, 2, 5, 4, 3, 2],
  [0, 1, 0, 1, 2, 1, 4, 3, 2, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 2, 5, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck24_15 : ordersFromReflectedSeeds 6 4 [2,3,3,2,2,2] childSeeds24_15 = childOrders24_15 := by
  decide +kernel

end Jones.FourteenCrossing.Seven233222
