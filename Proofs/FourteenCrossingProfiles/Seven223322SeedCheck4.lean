import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck4_0
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck4_2
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck4_4
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck4_6
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck4_8
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck4_10
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck4_12
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223322

open ThirteenCrossing

def seeds4 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 2]
]

def orders4 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 3, 5, 4, 3, 2, 3, 2, 5],
  [0, 1, 0, 2, 1, 3, 4, 3, 2, 5, 4, 3, 2, 5],
  [0, 1, 0, 2, 1, 3, 5, 4, 3, 2, 3, 2, 5, 4],
  [0, 1, 0, 2, 1, 3, 4, 3, 2, 3, 2, 5, 4, 5],
  [0, 1, 0, 2, 1, 3, 3, 2, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 2, 1, 3, 3, 2, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 2, 1, 4, 3, 2, 5, 4, 3, 3, 2, 5],
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 3, 2, 5],
  [0, 1, 0, 2, 1, 3, 2, 5, 4, 3, 3, 2, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 2, 5, 4, 5],
  [0, 1, 0, 2, 1, 3, 2, 3, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 2, 1, 4, 3, 5, 4, 3, 2, 2, 3, 5],
  [0, 1, 0, 2, 1, 4, 3, 3, 2, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 4, 3, 2, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 5, 4, 3, 2, 2, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 4, 3, 2, 2, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 3, 3, 2, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 3, 2, 2, 4, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 2, 4, 3, 5, 4, 3, 2, 3, 5],
  [0, 1, 0, 2, 1, 2, 5, 4, 3, 3, 2, 5, 4, 3],
  [0, 1, 0, 2, 1, 2, 4, 3, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 2, 3, 5, 4, 3, 2, 5, 4, 3],
  [0, 1, 0, 2, 1, 2, 3, 4, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 2, 3, 5, 4, 3, 2, 3, 5, 4],
  [0, 1, 0, 2, 1, 2, 3, 4, 3, 2, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 2, 3, 3, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 2, 3, 3, 2, 4, 3, 5, 4, 5],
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
private theorem children_eq :
    extendProfileSeeds [2,2,3,3,2,2] 3 seeds4 =
      childSeeds4_0 ++ childSeeds4_2 ++ childSeeds4_4 ++ childSeeds4_6 ++ childSeeds4_8 ++ childSeeds4_10 ++ childSeeds4_12 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck4 : ordersFromReflectedSeeds 6 3 [2,2,3,3,2,2] seeds4 = orders4 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck4_0, childCheck4_2, childCheck4_4, childCheck4_6, childCheck4_8, childCheck4_10, childCheck4_12]
  decide +kernel

end Jones.FourteenCrossing.Seven223322
