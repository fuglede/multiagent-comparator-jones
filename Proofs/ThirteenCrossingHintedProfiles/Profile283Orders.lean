import Proofs.ThirteenCrossingHintedProfiles.Profile283Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile283Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile283Seed2

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders283_exact : ordersFor 3 [2, 8, 3] = orders283 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [2, 8, 3] (maximalRunSeeds [2, 8, 3] 2) = _
  simp only [seeds283_exact, ordersFromReflectedLastSeeds_append, seed283_0_orders, seed283_1_orders, seed283_2_orders]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
