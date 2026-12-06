import Proofs.ThirteenCrossingHintedProfiles.Profile553Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile553Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile553Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile553Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile553Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile553Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile553Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile553Seed7

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem orders553_exact : ordersFor 3 [5, 5, 3] = orders553 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [5, 5, 3] (maximalRunSeeds [5, 5, 3] 2) = _
  simp only [seeds553_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed553_0, ordersFromSeed553_1, ordersFromSeed553_2, ordersFromSeed553_3, ordersFromSeed553_4, ordersFromSeed553_5, ordersFromSeed553_6, ordersFromSeed553_7]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
