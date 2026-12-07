import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed7
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed8
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed9
import Proofs.ThirteenCrossingHintedProfiles.Profile562Seed10

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem orders562_exact : ordersFor 3 [5, 6, 2] = orders562 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [5, 6, 2] (maximalRunSeeds [5, 6, 2] 2) = _
  simp only [seeds562_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed562_0, ordersFromSeed562_1, ordersFromSeed562_2, ordersFromSeed562_3, ordersFromSeed562_4, ordersFromSeed562_5, ordersFromSeed562_6, ordersFromSeed562_7, ordersFromSeed562_8, ordersFromSeed562_9, ordersFromSeed562_10]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
