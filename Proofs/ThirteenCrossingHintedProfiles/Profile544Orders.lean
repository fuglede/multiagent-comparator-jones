import Proofs.ThirteenCrossingHintedProfiles.Profile544Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile544Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile544Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile544Seed3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders544_exact : ordersFor 3 [5, 4, 4] = orders544 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [5, 4, 4] (maximalRunSeeds [5, 4, 4] 2) = _
  simp only [seeds544_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed544_0, ordersFromSeed544_1, ordersFromSeed544_2, ordersFromSeed544_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
