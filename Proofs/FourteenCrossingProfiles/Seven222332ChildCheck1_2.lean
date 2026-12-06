import Proofs.FourteenCrossingProfiles.Seven222332LastCheck1_2_0
import Proofs.FourteenCrossingProfiles.Seven222332LastCheck1_2_4
import Proofs.FourteenCrossingProfiles.Seven222332LastCheck1_2_8
import Proofs.FourteenCrossingProfiles.Seven222332LastCheck1_2_12
import Proofs.FourteenCrossingProfiles.Seven222332LastCheck1_2_16
import Proofs.FourteenCrossingProfiles.Seven222332LastCheck1_2_20
import Proofs.FourteenCrossingProfiles.Seven222332LastCheck1_2_24
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222332

open ThirteenCrossing

def childSeeds1_2 : List (List Nat) := [
  [0, 1, 0, 3, 2, 1, 3, 2, 3],
  [0, 1, 0, 2, 1, 3, 3, 2, 3]
]

def childOrders1_2 : List (List Nat) := [
  [0, 1, 0, 3, 2, 1, 4, 5, 4, 3, 2, 3, 4, 5],
  [0, 1, 0, 3, 2, 1, 4, 3, 2, 5, 4, 3, 4, 5],
  [0, 1, 0, 3, 2, 1, 3, 2, 4, 5, 4, 3, 4, 5],
  [0, 1, 0, 2, 1, 5, 4, 3, 4, 5, 4, 3, 2, 3],
  [0, 1, 0, 2, 1, 4, 3, 4, 5, 4, 3, 2, 3, 5],
  [0, 1, 0, 2, 1, 4, 3, 5, 4, 3, 2, 4, 3, 5],
  [0, 1, 0, 2, 1, 4, 3, 4, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 4, 5, 4, 3, 2, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 5, 4, 3, 2, 4, 5, 4, 3],
  [0, 1, 0, 2, 1, 3, 4, 3, 2, 4, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 4, 3, 5, 4, 3, 2, 3, 4, 5],
  [0, 1, 0, 2, 1, 3, 4, 5, 4, 3, 2, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 4, 5, 4, 3, 2, 3, 4, 5],
  [0, 1, 0, 2, 1, 3, 5, 4, 3, 2, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 4, 3, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 5, 4, 3, 2, 3, 4, 5, 4]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem lastSeeds_eq :
    extendProfileSeeds [2,2,2,3,3,2] 4 childSeeds1_2 =
      lastSeeds1_2_0 ++ lastSeeds1_2_4 ++ lastSeeds1_2_8 ++ lastSeeds1_2_12 ++ lastSeeds1_2_16 ++ lastSeeds1_2_20 ++ lastSeeds1_2_24 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem childCheck1_2 : ordersFromReflectedSeeds 6 4 [2,2,2,3,3,2] childSeeds1_2 =
    childOrders1_2 := by
  rw [ordersFromReflectedSeeds_from_next 6 4 _ _ (by decide), lastSeeds_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, lastCheck1_2_0, lastCheck1_2_4, lastCheck1_2_8, lastCheck1_2_12, lastCheck1_2_16, lastCheck1_2_20, lastCheck1_2_24]
  decide +kernel

end Jones.FourteenCrossing.Seven222332
