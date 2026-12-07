import Proofs.FourteenCrossingProfiles.Seven222242ChildCheck0_0
import Proofs.FourteenCrossingProfiles.Seven222242ChildCheck0_1
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven222242

open ThirteenCrossing

def seeds0 : List (List Nat) := [
  [0, 2, 1, 0, 2, 1]
]

def orders0 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem children_eq :
    extendProfileSeeds [2,2,2,2,4,2] 3 seeds0 =
      childSeeds0_0 ++ childSeeds0_1 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck0 : ordersFromReflectedSeeds 6 3 [2,2,2,2,4,2] seeds0 = orders0 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck0_0, childCheck0_1]
  decide +kernel

end Jones.FourteenCrossing.Seven222242
