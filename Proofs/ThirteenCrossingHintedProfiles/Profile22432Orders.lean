import Proofs.ThirteenCrossingHintedProfiles.Profile22432Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Seed6

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders22432_exact : ordersFor 5 [2, 2, 4, 3, 2] = orders22432 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds22432_exact, ordersFromReflectedSeeds_append, ordersFromSeed22432_0, ordersFromSeed22432_1, ordersFromSeed22432_2, ordersFromSeed22432_3, ordersFromSeed22432_4, ordersFromSeed22432_5, ordersFromSeed22432_6]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
