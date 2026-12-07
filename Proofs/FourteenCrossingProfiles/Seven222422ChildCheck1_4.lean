import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222422

open ThirteenCrossing

def childSeeds1_4 : List (List Nat) := [
  [0, 1, 0, 3, 2, 1, 3, 3, 2, 3],
  [0, 1, 0, 2, 1, 3, 3, 3, 2, 3]
]

def childOrders1_4 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 3, 5, 4, 3, 3, 2, 3, 5],
  [0, 1, 0, 2, 1, 5, 4, 3, 3, 5, 4, 3, 2, 3],
  [0, 1, 0, 2, 1, 4, 3, 3, 5, 4, 3, 2, 3, 5],
  [0, 1, 0, 2, 1, 3, 4, 3, 5, 4, 3, 2, 3, 5],
  [0, 1, 0, 2, 1, 4, 3, 3, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 5, 4, 3, 3, 2, 5, 4, 3],
  [0, 1, 0, 2, 1, 3, 4, 3, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 3, 4, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 5, 4, 3, 3, 2, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 4, 3, 3, 2, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 3, 3, 5, 4, 3, 2, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 3, 4, 3, 2, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 3, 3, 3, 2, 5, 4, 3, 5, 4]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck1_4 : ordersFromReflectedSeeds 6 4 [2,2,2,4,2,2] childSeeds1_4 = childOrders1_4 := by
  decide +kernel

end Jones.FourteenCrossing.Seven222422
