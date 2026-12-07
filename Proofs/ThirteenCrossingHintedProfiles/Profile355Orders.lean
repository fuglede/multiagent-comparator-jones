import Proofs.ThirteenCrossingHintedProfiles.Profile355Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile355Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile355Seed2

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders355_exact : ordersFor 3 [3, 5, 5] = orders355 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [3, 5, 5] (maximalRunSeeds [3, 5, 5] 2) = _
  simp only [seeds355_exact, ordersFromReflectedLastSeeds_append, seed355_0_orders, seed355_1_orders, seed355_2_orders]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
