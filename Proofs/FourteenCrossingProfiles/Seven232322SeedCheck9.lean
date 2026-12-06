import Proofs.FourteenCrossingProfiles.Seven232322ChildCheck9_0
import Proofs.FourteenCrossingProfiles.Seven232322ChildCheck9_2
import Proofs.FourteenCrossingProfiles.Seven232322ChildCheck9_4
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven232322

open ThirteenCrossing

def seeds9 : List (List Nat) := [
  [0, 1, 0, 1, 2, 1, 2]
]

def orders9 : List (List Nat) := [
  [0, 1, 0, 1, 5, 4, 3, 5, 4, 3, 2, 1, 3, 2],
  [0, 1, 0, 1, 4, 3, 5, 4, 3, 2, 1, 3, 2, 5],
  [0, 1, 0, 1, 5, 4, 3, 3, 2, 1, 5, 4, 3, 2],
  [0, 1, 0, 1, 4, 3, 3, 2, 1, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 3, 5, 4, 3, 2, 1, 5, 4, 3, 2],
  [0, 1, 0, 1, 3, 4, 3, 2, 1, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 3, 5, 4, 3, 2, 1, 3, 2, 5, 4],
  [0, 1, 0, 1, 3, 4, 3, 2, 1, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 3, 3, 2, 1, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 1, 3, 3, 2, 1, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 5, 4, 3, 2, 1, 5, 4, 3, 3, 2],
  [0, 1, 0, 1, 4, 3, 2, 1, 5, 4, 3, 3, 2, 5],
  [0, 1, 0, 1, 5, 4, 3, 2, 1, 3, 5, 4, 3, 2],
  [0, 1, 0, 1, 4, 3, 2, 1, 3, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 3, 2, 1, 5, 4, 3, 5, 4, 3, 2],
  [0, 1, 0, 1, 3, 2, 1, 4, 3, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 3, 2, 1, 5, 4, 3, 3, 2, 5, 4],
  [0, 1, 0, 1, 3, 2, 1, 4, 3, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 3, 2, 1, 3, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 1, 3, 2, 1, 3, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 3, 2, 1, 5, 4, 3, 2, 5, 4, 3],
  [0, 1, 0, 1, 3, 2, 1, 4, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 1, 3, 2, 1, 5, 4, 3, 2, 3, 5, 4],
  [0, 1, 0, 1, 3, 2, 1, 4, 3, 2, 3, 5, 4, 5],
  [0, 1, 0, 1, 3, 2, 1, 3, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 1, 3, 2, 1, 3, 2, 4, 3, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 5, 4, 3, 5, 4, 3, 2, 3],
  [0, 1, 0, 1, 2, 1, 4, 3, 5, 4, 3, 2, 3, 5],
  [0, 1, 0, 1, 2, 1, 5, 4, 3, 3, 2, 5, 4, 3],
  [0, 1, 0, 1, 2, 1, 4, 3, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 1, 3, 5, 4, 3, 2, 5, 4, 3],
  [0, 1, 0, 1, 2, 1, 3, 4, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 1, 3, 5, 4, 3, 2, 3, 5, 4],
  [0, 1, 0, 1, 2, 1, 3, 4, 3, 2, 3, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 3, 3, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 1, 2, 1, 3, 3, 2, 4, 3, 5, 4, 5],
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
private theorem children_eq :
    extendProfileSeeds [2,3,2,3,2,2] 3 seeds9 =
      childSeeds9_0 ++ childSeeds9_2 ++ childSeeds9_4 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck9 : ordersFromReflectedSeeds 6 3 [2,3,2,3,2,2] seeds9 = orders9 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck9_0, childCheck9_2, childCheck9_4]
  decide +kernel

end Jones.FourteenCrossing.Seven232322
