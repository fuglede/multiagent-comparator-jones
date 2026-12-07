import Proofs.ThirteenCrossingHintedProfiles.Profile463Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile463Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile463Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile463Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile463Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile463Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile463Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile463Seed7

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem orders463_exact : ordersFor 3 [4, 6, 3] = orders463 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [4, 6, 3] (maximalRunSeeds [4, 6, 3] 2) = _
  simp only [seeds463_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed463_0, ordersFromSeed463_1, ordersFromSeed463_2, ordersFromSeed463_3, ordersFromSeed463_4, ordersFromSeed463_5, ordersFromSeed463_6, ordersFromSeed463_7]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
