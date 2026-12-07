import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven232322

open ThirteenCrossing

def childSeeds9_4 : List (List Nat) := [
  [0, 1, 0, 1, 2, 1, 3, 2, 3, 3]
]

def childOrders9_4 : List (List Nat) := [
  [0, 1, 0, 1, 2, 1, 5, 4, 3, 2, 5, 4, 3, 3],
  [0, 1, 0, 1, 2, 1, 4, 3, 2, 5, 4, 3, 3, 5],
  [0, 1, 0, 1, 2, 1, 5, 4, 3, 2, 3, 5, 4, 3],
  [0, 1, 0, 1, 2, 1, 4, 3, 2, 3, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 5, 4, 3, 5, 4, 3],
  [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 5, 4, 3, 3, 5, 4],
  [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 3, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 3, 5, 4, 3, 5, 4],
  [0, 1, 0, 1, 2, 1, 3, 2, 3, 4, 3, 5, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck9_4 : ordersFromReflectedSeeds 6 4 [2,3,2,3,2,2] childSeeds9_4 = childOrders9_4 := by
  decide +kernel

end Jones.FourteenCrossing.Seven232322
