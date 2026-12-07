import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223322

open ThirteenCrossing

def childSeeds2_4 : List (List Nat) := [
  [0, 2, 1, 0, 3, 3, 2, 1, 3, 2],
  [0, 3, 2, 1, 0, 2, 1, 3, 3, 2]
]

def childOrders2_4 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck2_4 : ordersFromReflectedSeeds 6 4 [2,2,3,3,2,2] childSeeds2_4 = childOrders2_4 := by
  decide +kernel

end Jones.FourteenCrossing.Seven223322
