import Proofs.ThirteenCrossingHintedProfiles.Profile733Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile733Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile733Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile733Seed3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders733_exact : ordersFor 3 [7, 3, 3] = orders733 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [7, 3, 3] (maximalRunSeeds [7, 3, 3] 2) = _
  simp only [seeds733_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed733_0, ordersFromSeed733_1, ordersFromSeed733_2, ordersFromSeed733_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
