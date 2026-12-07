import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223322

open ThirteenCrossing

def childSeeds4_12 : List (List Nat) := [
  [0, 1, 0, 2, 1, 3, 2, 2, 3, 3],
  [0, 1, 0, 2, 1, 2, 3, 2, 3, 3]
]

def childOrders4_12 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 3, 2, 2, 5, 4, 3, 3, 5],
  [0, 1, 0, 2, 1, 5, 4, 3, 2, 2, 3, 5, 4, 3],
  [0, 1, 0, 2, 1, 4, 3, 2, 2, 3, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 2, 2, 4, 3, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 2, 2, 5, 4, 3, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 2, 4, 3, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 3, 2, 2, 3, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 2, 5, 4, 3, 2, 5, 4, 3, 3],
  [0, 1, 0, 2, 1, 2, 4, 3, 2, 5, 4, 3, 3, 5],
  [0, 1, 0, 2, 1, 2, 5, 4, 3, 2, 3, 5, 4, 3],
  [0, 1, 0, 2, 1, 2, 4, 3, 2, 3, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 2, 3, 2, 5, 4, 3, 5, 4, 3],
  [0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 2, 3, 2, 5, 4, 3, 3, 5, 4],
  [0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 2, 3, 2, 3, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 2, 3, 2, 3, 4, 3, 5, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck4_12 : ordersFromReflectedSeeds 6 4 [2,2,3,3,2,2] childSeeds4_12 = childOrders4_12 := by
  decide +kernel

end Jones.FourteenCrossing.Seven223322
