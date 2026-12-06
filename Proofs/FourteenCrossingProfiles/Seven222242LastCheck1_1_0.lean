import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222242

open ThirteenCrossing

def lastSeeds1_1_0 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 4, 4, 3, 2, 4, 3],
  [0, 1, 0, 2, 1, 4, 4, 3, 2, 4, 4, 3],
  [0, 1, 0, 2, 1, 4, 3, 2, 4, 4, 4, 3],
  [0, 1, 0, 2, 1, 4, 4, 3, 2, 4, 3, 4]
]

def lastOrders1_1_0 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 3, 2, 5, 4, 4, 4, 3, 5],
  [0, 1, 0, 2, 1, 4, 3, 2, 4, 4, 5, 4, 3, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lastCheck1_1_0 : ordersFromReflectedSeeds 6 5 [2,2,2,2,4,2] lastSeeds1_1_0 = lastOrders1_1_0 := by
  decide +kernel

end Jones.FourteenCrossing.Seven222242
