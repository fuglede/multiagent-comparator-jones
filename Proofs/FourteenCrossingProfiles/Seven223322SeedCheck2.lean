import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck2_0
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck2_2
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck2_4
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck2_6
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck2_8
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck2_10
import Proofs.FourteenCrossingProfiles.Seven223322ChildCheck2_12
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223322

open ThirteenCrossing

def seeds2 : List (List Nat) := [
  [0, 2, 1, 0, 2, 1, 2]
]

def orders2 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem children_eq :
    extendProfileSeeds [2,2,3,3,2,2] 3 seeds2 =
      childSeeds2_0 ++ childSeeds2_2 ++ childSeeds2_4 ++ childSeeds2_6 ++ childSeeds2_8 ++ childSeeds2_10 ++ childSeeds2_12 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck2 : ordersFromReflectedSeeds 6 3 [2,2,3,3,2,2] seeds2 = orders2 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck2_0, childCheck2_2, childCheck2_4, childCheck2_6, childCheck2_8, childCheck2_10, childCheck2_12]
  decide +kernel

end Jones.FourteenCrossing.Seven223322
