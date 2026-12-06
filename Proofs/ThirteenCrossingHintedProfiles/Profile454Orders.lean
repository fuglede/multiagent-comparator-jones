import Proofs.ThirteenCrossingHintedProfiles.Profile454Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile454Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile454Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile454Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile454Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile454Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile454Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile454Seed7

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders454_exact : ordersFor 3 [4, 5, 4] = orders454 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [4, 5, 4] (maximalRunSeeds [4, 5, 4] 2) = _
  simp only [seeds454_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed454_0, ordersFromSeed454_1, ordersFromSeed454_2, ordersFromSeed454_3, ordersFromSeed454_4, ordersFromSeed454_5, ordersFromSeed454_6, ordersFromSeed454_7]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
