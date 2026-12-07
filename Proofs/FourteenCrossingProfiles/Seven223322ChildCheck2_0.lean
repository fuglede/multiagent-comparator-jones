import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223322

open ThirteenCrossing

def childSeeds2_0 : List (List Nat) := [
  [0, 3, 3, 2, 1, 0, 3, 2, 1, 2],
  [0, 3, 2, 1, 0, 3, 3, 2, 1, 2]
]

def childOrders2_0 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck2_0 : ordersFromReflectedSeeds 6 4 [2,2,3,3,2,2] childSeeds2_0 = childOrders2_0 := by
  decide +kernel

end Jones.FourteenCrossing.Seven223322
