import Proofs.ThirteenCrossingOrderCover

namespace Jones.ThirteenCrossing.EmptyProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem empty346 : ordersFor 3 [3, 4, 6] = [] := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem empty265 : ordersFor 3 [2, 6, 5] = [] := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  decide +kernel

end Jones.ThirteenCrossing.EmptyProfiles
