import Proofs.FourteenCrossingProfiles.Seven233222ChildCheck24_0
import Proofs.FourteenCrossingProfiles.Seven233222ChildCheck24_3
import Proofs.FourteenCrossingProfiles.Seven233222ChildCheck24_6
import Proofs.FourteenCrossingProfiles.Seven233222ChildCheck24_9
import Proofs.FourteenCrossingProfiles.Seven233222ChildCheck24_12
import Proofs.FourteenCrossingProfiles.Seven233222ChildCheck24_15
import Proofs.FourteenCrossingProfiles.Seven233222ChildCheck24_18
import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven233222

open ThirteenCrossing

def seeds24 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 1, 2],
  [0, 1, 0, 1, 2, 2, 1, 2],
  [0, 1, 0, 2, 1, 1, 2, 2],
  [0, 1, 0, 1, 2, 1, 2, 2]
]

def orders24 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 3, 2, 1, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 3, 2, 1, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 3, 2, 1, 2, 4, 3, 5, 4, 5],
  [0, 1, 0, 2, 1, 2, 1, 5, 4, 3, 2, 5, 4, 3],
  [0, 1, 0, 2, 1, 2, 1, 4, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 2, 1, 2, 1, 3, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 2, 1, 2, 1, 3, 2, 4, 3, 5, 4, 5],
  [0, 1, 0, 1, 5, 4, 3, 2, 5, 4, 3, 2, 1, 2],
  [0, 1, 0, 1, 4, 3, 2, 5, 4, 3, 2, 1, 2, 5],
  [0, 1, 0, 1, 3, 2, 5, 4, 3, 2, 1, 2, 5, 4],
  [0, 1, 0, 1, 3, 2, 4, 3, 2, 1, 2, 5, 4, 5],
  [0, 1, 0, 1, 2, 5, 4, 3, 2, 1, 5, 4, 3, 2],
  [0, 1, 0, 1, 2, 4, 3, 2, 1, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 2, 3, 2, 1, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 1, 2, 3, 2, 1, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 2, 5, 4, 3, 2, 1, 2, 5, 4, 3],
  [0, 1, 0, 1, 2, 4, 3, 2, 1, 2, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 3, 2, 1, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 1, 2, 3, 2, 1, 2, 4, 3, 5, 4, 5],
  [0, 1, 0, 1, 5, 4, 3, 2, 1, 2, 5, 4, 3, 2],
  [0, 1, 0, 1, 4, 3, 2, 1, 2, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 3, 2, 1, 2, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 1, 3, 2, 1, 2, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 5, 4, 3, 2, 5, 4, 3, 2],
  [0, 1, 0, 1, 2, 1, 4, 3, 2, 5, 4, 3, 2, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 5, 4, 3, 2, 5, 4],
  [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 2, 5, 4, 3, 2, 5, 4, 3],
  [0, 1, 0, 1, 2, 1, 2, 4, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 1, 2, 3, 2, 5, 4, 3, 5, 4],
  [0, 1, 0, 1, 2, 1, 2, 3, 2, 4, 3, 5, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem children_eq :
    extendProfileSeeds [2,3,3,2,2,2] 3 seeds24 =
      childSeeds24_0 ++ childSeeds24_3 ++ childSeeds24_6 ++ childSeeds24_9 ++ childSeeds24_12 ++ childSeeds24_15 ++ childSeeds24_18 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck24 : ordersFromReflectedSeeds 6 3 [2,3,3,2,2,2] seeds24 = orders24 := by
  rw [ordersFromReflectedSeeds_from_next 6 3 _ _ (by decide), children_eq]
  simp only [Nat.reduceAdd, ordersFromReflectedSeeds_append, childCheck24_0, childCheck24_3, childCheck24_6, childCheck24_9, childCheck24_12, childCheck24_15, childCheck24_18]
  decide +kernel

end Jones.FourteenCrossing.Seven233222
