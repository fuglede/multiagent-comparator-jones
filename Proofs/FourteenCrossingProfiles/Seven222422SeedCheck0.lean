import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck0_0
import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck0_2
import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck0_4
import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck0_6
import Proofs.FourteenCrossingProfiles.Seven222422ChildCheck0_8
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222422

open ThirteenCrossing

def seeds0 : List (List Nat) := [
  [0, 2, 1, 0, 2, 1]
]

def orders0 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem children_eq :
    extendProfileSeeds [2,2,2,4,2,2] 3 seeds0 =
      childSeeds0_0 ++ childSeeds0_2 ++ childSeeds0_4 ++ childSeeds0_6 ++ childSeeds0_8 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck0 : ordersFromReflectedSeeds 6 3 [2,2,2,4,2,2] seeds0 = orders0 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck0_0, childCheck0_2, childCheck0_4, childCheck0_6, childCheck0_8]
  decide +kernel

end Jones.FourteenCrossing.Seven222422
