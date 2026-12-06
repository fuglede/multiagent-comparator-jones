import Proofs.FourteenCrossingProfiles.Seven222242LastCheck1_1_0
import Proofs.FourteenCrossingProfiles.Seven222242LastCheck1_1_4
import Proofs.FourteenCrossingProfiles.Seven222242LastCheck1_1_8
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222242

open ThirteenCrossing

def childSeeds1_1 : List (List Nat) := [
  [0, 1, 0, 2, 1, 3, 2, 3]
]

def childOrders1_1 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 3, 2, 5, 4, 4, 4, 3, 5],
  [0, 1, 0, 2, 1, 4, 3, 2, 4, 4, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 4, 3, 2, 5, 4, 4, 3, 4, 5],
  [0, 1, 0, 2, 1, 3, 2, 5, 4, 4, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 4, 4, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 4, 5, 4, 4, 3, 4, 5],
  [0, 1, 0, 2, 1, 4, 3, 2, 5, 4, 3, 4, 4, 5],
  [0, 1, 0, 2, 1, 3, 2, 5, 4, 4, 3, 4, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 4, 5, 4, 3, 4, 4, 5],
  [0, 1, 0, 2, 1, 3, 2, 5, 4, 3, 4, 4, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 4, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem lastSeeds_eq :
    extendProfileSeeds [2,2,2,2,4,2] 4 childSeeds1_1 =
      lastSeeds1_1_0 ++ lastSeeds1_1_4 ++ lastSeeds1_1_8 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck1_1 : ordersFromReflectedSeeds 6 4 [2,2,2,2,4,2] childSeeds1_1 =
    childOrders1_1 := by
  rw [ordersFromReflectedSeeds_from_next 6 4 _ _ (by decide), lastSeeds_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, lastCheck1_1_0, lastCheck1_1_4, lastCheck1_1_8]
  decide +kernel

end Jones.FourteenCrossing.Seven222242
