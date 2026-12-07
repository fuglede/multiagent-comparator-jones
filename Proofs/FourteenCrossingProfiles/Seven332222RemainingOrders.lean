import Proofs.FourteenCrossingRegisteredOrderExclusions
import Proofs.FourteenCrossingOrderCover

/-! The seven-strand 3, 3, 2, 2, 2, 2 orders retained after lowering. -/

namespace Jones.FourteenCrossing.Seven332222

open ThirteenCrossing

def remainingOrders : List (List Nat) := [
  [0, 0, 1, 0, 2, 1, 3, 2, 1, 4, 3, 5, 4, 5],
  [0, 0, 1, 0, 2, 1, 1, 3, 2, 4, 3, 5, 4, 5],
  [0, 0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 5, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    (ordersFor 6 [3,3,2,2,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r) =
      remainingOrders := by
  rw [ordersFor_eq_reflectedSeeds 6 2 _ (by decide) (by decide)]
  decide +kernel

end Jones.FourteenCrossing.Seven332222
