import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222242

open ThirteenCrossing

def lastSeeds1_1_8 : List (List Nat) := [
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 4, 4]
]

def lastOrders1_1_8 : List (List Nat) := [
  [0, 1, 0, 2, 1, 3, 2, 5, 4, 3, 4, 4, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 4, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lastCheck1_1_8 : ordersFromReflectedSeeds 6 5 [2,2,2,2,4,2] lastSeeds1_1_8 = lastOrders1_1_8 := by
  decide +kernel

end Jones.FourteenCrossing.Seven222242
