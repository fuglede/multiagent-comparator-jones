import Proofs.ThirteenCrossingOrderCover

namespace Jones.ThirteenCrossing.EmptyProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem empty22243 : ordersFor 5 [2, 2, 2, 4, 3] = [] := by
  rw [ordersFor_eq_reflectedLastSeeds 5 (by decide) _]
  decide +kernel

end Jones.ThirteenCrossing.EmptyProfiles
