import Proofs.ThirteenCrossingHintedProfiles.Profile32332Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Seed4

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders32332_exact : ordersFor 5 [3, 2, 3, 3, 2] = orders32332 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds32332_exact, ordersFromReflectedSeeds_append, ordersFromSeed32332_0, ordersFromSeed32332_1, ordersFromSeed32332_2, ordersFromSeed32332_3, ordersFromSeed32332_4]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
