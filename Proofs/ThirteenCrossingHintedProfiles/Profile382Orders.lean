import Proofs.ThirteenCrossingHintedProfiles.Profile382Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile382Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile382Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile382Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile382Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile382Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile382Seed6

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders382_exact : ordersFor 3 [3, 8, 2] = orders382 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [3, 8, 2] (maximalRunSeeds [3, 8, 2] 2) = _
  simp only [seeds382_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed382_0, ordersFromSeed382_1, ordersFromSeed382_2, ordersFromSeed382_3, ordersFromSeed382_4, ordersFromSeed382_5, ordersFromSeed382_6]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
