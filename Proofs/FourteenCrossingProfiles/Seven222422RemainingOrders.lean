import Proofs.FourteenCrossingProfiles.Seven222422SeedCheck0
import Proofs.FourteenCrossingProfiles.Seven222422SeedCheck1
import Proofs.FourteenCrossingRegisteredOrderExclusions
import Proofs.FourteenCrossingOrderCover

/-! The seven-strand 2, 2, 2, 4, 2, 2 orders retained after lowering. -/

namespace Jones.FourteenCrossing.Seven222422

open ThirteenCrossing

def remainingOrders : List (List Nat) := [
  [0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 3, 5, 4, 5]
]

private def allSeeds : List (List Nat) :=
  seeds0 ++ seeds1

private def fullOrders : List (List Nat) :=
  orders0 ++ orders1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem seeds_eq : maximalRunSeeds [2,2,2,4,2,2] 3 = allSeeds := by
  rw [← maximalRunSeedsFromTwo_eq]
  decide +kernel

private theorem orders_eq : ordersFor 6 [2,2,2,4,2,2] = fullOrders := by
  rw [ordersFor_eq_reflectedSeeds 6 3 _ (by decide) (by decide), seeds_eq]
  simp only [allSeeds, fullOrders, ordersFromReflectedSeeds_append, seedCheck0, seedCheck1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    (ordersFor 6 [2,2,2,4,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r) =
      remainingOrders := by
  rw [orders_eq]
  decide +kernel

end Jones.FourteenCrossing.Seven222422
