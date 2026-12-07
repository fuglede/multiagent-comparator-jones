import Proofs.FourteenCrossingProfiles.Seven233222SeedCheck0
import Proofs.FourteenCrossingProfiles.Seven233222SeedCheck4
import Proofs.FourteenCrossingProfiles.Seven233222SeedCheck8
import Proofs.FourteenCrossingProfiles.Seven233222SeedCheck12
import Proofs.FourteenCrossingProfiles.Seven233222SeedCheck16
import Proofs.FourteenCrossingProfiles.Seven233222SeedCheck20
import Proofs.FourteenCrossingProfiles.Seven233222SeedCheck24
import Proofs.FourteenCrossingRegisteredOrderExclusions
import Proofs.FourteenCrossingOrderCover

/-! The seven-strand 2, 3, 3, 2, 2, 2 orders retained after lowering. -/

namespace Jones.FourteenCrossing.Seven233222

open ThirteenCrossing

def remainingOrders : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 1, 3, 2, 4, 3, 5, 4, 5],
  [0, 1, 0, 1, 2, 3, 2, 1, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 2, 3, 2, 1, 2, 4, 3, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 2, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 2, 3, 2, 4, 3, 5, 4, 5]
]

private def allSeeds : List (List Nat) :=
  seeds0 ++ seeds4 ++ seeds8 ++ seeds12 ++ seeds16 ++ seeds20 ++ seeds24

private def fullOrders : List (List Nat) :=
  orders0 ++ orders4 ++ orders8 ++ orders12 ++ orders16 ++ orders20 ++ orders24

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem seeds_eq : maximalRunSeeds [2,3,3,2,2,2] 3 = allSeeds := by
  rw [← maximalRunSeedsFromTwo_eq]
  decide +kernel

private theorem orders_eq : ordersFor 6 [2,3,3,2,2,2] = fullOrders := by
  rw [ordersFor_eq_reflectedSeeds 6 3 _ (by decide) (by decide), seeds_eq]
  simp only [allSeeds, fullOrders, ordersFromReflectedSeeds_append, seedCheck0, seedCheck4, seedCheck8, seedCheck12, seedCheck16, seedCheck20, seedCheck24]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    (ordersFor 6 [2,3,3,2,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r) =
      remainingOrders := by
  rw [orders_eq]
  decide +kernel

end Jones.FourteenCrossing.Seven233222
