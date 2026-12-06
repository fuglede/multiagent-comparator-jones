import Proofs.ThirteenCrossingHintedProfiles.Profile22342Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Seed4

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders22342_exact : ordersFor 5 [2, 2, 3, 4, 2] = orders22342 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds22342_exact, ordersFromReflectedSeeds_append, ordersFromSeed22342_0, ordersFromSeed22342_1, ordersFromSeed22342_2, ordersFromSeed22342_3, ordersFromSeed22342_4]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
