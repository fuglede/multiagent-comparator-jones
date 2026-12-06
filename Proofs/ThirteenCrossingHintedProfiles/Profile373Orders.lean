import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed6

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem orders373_exact : ordersFor 3 [3, 7, 3] = orders373 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [3, 7, 3] (maximalRunSeeds [3, 7, 3] 2) = _
  simp only [seeds373_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed373_0, ordersFromSeed373_1, ordersFromSeed373_2, ordersFromSeed373_3, ordersFromSeed373_4, ordersFromSeed373_5, ordersFromSeed373_6]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
