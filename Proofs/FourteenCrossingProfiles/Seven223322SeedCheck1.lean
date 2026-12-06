import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck1_0
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck1_2
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck1_4
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck1_6
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck1_8
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck1_10
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck1_12
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223322

open ThirteenCrossing

def seeds1 : List (List Nat) := [
  [0, 2, 1, 0, 2, 2, 1]
]

def orders1 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem children_eq :
    extendProfileSeeds [2,2,3,3,2,2] 3 seeds1 =
      childSeeds1_0 ++ childSeeds1_2 ++ childSeeds1_4 ++ childSeeds1_6 ++ childSeeds1_8 ++ childSeeds1_10 ++ childSeeds1_12 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck1 : ordersFromReflectedSeeds 6 3 [2,2,3,3,2,2] seeds1 = orders1 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck1_0, childCheck1_2, childCheck1_4, childCheck1_6, childCheck1_8, childCheck1_10, childCheck1_12]
  decide +kernel

end Jones.FourteenCrossing.Seven223322
