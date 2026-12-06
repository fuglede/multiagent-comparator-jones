import Proofs.FourteenCrossingProfiles.Seven223232ChildCheck3_0
import Proofs.FourteenCrossingProfiles.Seven223232ChildCheck3_2
import Proofs.FourteenCrossingProfiles.Seven223232ChildCheck3_4
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven223232

open ThirteenCrossing

def seeds3 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 2]
]

def orders3 : List (List Nat) := [
  [0, 1, 0, 2, 4, 3, 2, 1, 2, 5, 4, 3, 4, 5],
  [0, 1, 0, 2, 3, 2, 1, 2, 4, 5, 4, 3, 4, 5],
  [0, 1, 0, 2, 3, 2, 1, 2, 5, 4, 3, 4, 5, 4],
  [0, 1, 0, 2, 2, 1, 4, 3, 2, 5, 4, 3, 4, 5],
  [0, 1, 0, 2, 2, 1, 3, 2, 4, 5, 4, 3, 4, 5],
  [0, 1, 0, 2, 2, 1, 3, 2, 5, 4, 3, 4, 5, 4]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem children_eq :
    extendProfileSeeds [2,2,3,2,3,2] 3 seeds3 =
      childSeeds3_0 ++ childSeeds3_2 ++ childSeeds3_4 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck3 : ordersFromReflectedSeeds 6 3 [2,2,3,2,3,2] seeds3 = orders3 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck3_0, childCheck3_2, childCheck3_4]
  decide +kernel

end Jones.FourteenCrossing.Seven223232
