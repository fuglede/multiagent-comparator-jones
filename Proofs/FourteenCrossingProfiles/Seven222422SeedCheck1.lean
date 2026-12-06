import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck1_0
import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck1_2
import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck1_4
import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck1_6
import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck1_8
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222422

open ThirteenCrossing

def seeds1 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2]
]

def orders1 : List (List Nat) := [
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
  [0, 1, 0, 2, 1, 3, 3, 3, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 4, 3, 2, 5, 4, 3, 3, 3, 5],
  [0, 1, 0, 2, 1, 5, 4, 3, 2, 3, 5, 4, 3, 3],
  [0, 1, 0, 2, 1, 4, 3, 2, 3, 5, 4, 3, 3, 5],
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 3, 3, 5],
  [0, 1, 0, 2, 1, 5, 4, 3, 2, 3, 3, 5, 4, 3],
  [0, 1, 0, 2, 1, 4, 3, 2, 3, 3, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 2, 5, 4, 3, 3, 5, 4, 3],
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 2, 5, 4, 3, 3, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 3, 2, 3, 5, 4, 3, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 3, 2, 3, 3, 5, 4, 3, 5, 4]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem children_eq :
    extendProfileSeeds [2,2,2,4,2,2] 3 seeds1 =
      childSeeds1_0 ++ childSeeds1_2 ++ childSeeds1_4 ++ childSeeds1_6 ++ childSeeds1_8 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck1 : ordersFromReflectedSeeds 6 3 [2,2,2,4,2,2] seeds1 = orders1 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck1_0, childCheck1_2, childCheck1_4, childCheck1_6, childCheck1_8]
  decide +kernel

end Jones.FourteenCrossing.Seven222422
