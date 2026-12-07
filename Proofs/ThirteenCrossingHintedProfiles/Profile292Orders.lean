import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem orders292_exact : ordersFor 3 [2, 9, 2] = orders292 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
