import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck0
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck1
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck2
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck3
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck4
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck5
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck6
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck7
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck8
import Proofs.FourteenCrossingProfiles.Seven232322SeedCheck9
import Proofs.FourteenCrossingRegisteredOrderExclusions
import Proofs.FourteenCrossingOrderCover

/-! The seven-strand 2, 3, 2, 3, 2, 2 orders retained after lowering. -/

namespace Jones.FourteenCrossing.Seven232322

open ThirteenCrossing

def remainingOrders : List (List Nat) := [
  [0, 1, 0, 1, 2, 1, 3, 4, 3, 2, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 1, 3, 4, 3, 2, 3, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 3, 3, 2, 4, 3, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 5, 4, 3, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 3, 5, 4, 5],
  [0, 1, 0, 1, 2, 1, 3, 2, 3, 4, 3, 5, 4, 5]
]

private def allSeeds : List (List Nat) :=
  seeds0 ++ seeds1 ++ seeds2 ++ seeds3 ++ seeds4 ++ seeds5 ++ seeds6 ++ seeds7 ++ seeds8 ++ seeds9

private def fullOrders : List (List Nat) :=
  orders0 ++ orders1 ++ orders2 ++ orders3 ++ orders4 ++ orders5 ++ orders6 ++ orders7 ++ orders8 ++
  orders9

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem seeds_eq : maximalRunSeeds [2,3,2,3,2,2] 3 = allSeeds := by
  rw [← maximalRunSeedsFromTwo_eq]
  decide +kernel

private theorem orders_eq : ordersFor 6 [2,3,2,3,2,2] = fullOrders := by
  rw [ordersFor_eq_reflectedSeeds 6 3 _ (by decide) (by decide), seeds_eq]
  simp only [allSeeds, fullOrders, ordersFromReflectedSeeds_append, seedCheck0, seedCheck1, seedCheck2, seedCheck3, seedCheck4, seedCheck5, seedCheck6, seedCheck7, seedCheck8, seedCheck9]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    (ordersFor 6 [2,3,2,3,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r) =
      remainingOrders := by
  rw [orders_eq]
  decide +kernel

end Jones.FourteenCrossing.Seven232322
