import Proofs.ThirteenCrossingHintedProfiles.Profile742Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile742Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile742Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile742Seed3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders742_exact : ordersFor 3 [7, 4, 2] = orders742 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [7, 4, 2] (maximalRunSeeds [7, 4, 2] 2) = _
  simp only [seeds742_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed742_0, ordersFromSeed742_1, ordersFromSeed742_2, ordersFromSeed742_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
