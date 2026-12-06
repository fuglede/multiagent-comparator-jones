import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222332

open ThirteenCrossing

def lastSeeds1_2_0 : List (List Nat) := [
  [0, 1, 0, 4, 4, 3, 2, 1, 4, 3, 2, 3],
  [0, 1, 0, 4, 3, 2, 1, 4, 4, 3, 2, 3],
  [0, 1, 0, 4, 4, 3, 2, 1, 3, 2, 4, 3],
  [0, 1, 0, 4, 3, 2, 1, 4, 3, 2, 4, 3]
]

def lastOrders1_2_0 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lastCheck1_2_0 : ordersFromReflectedSeeds 6 5 [2,2,2,3,3,2] lastSeeds1_2_0 = lastOrders1_2_0 := by
  decide +kernel

end Jones.FourteenCrossing.Seven222332
