import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed7
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seed8

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders34222_exact : ordersFor 5 [3, 4, 2, 2, 2] = orders34222 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds34222_exact, ordersFromReflectedSeeds_append, ordersFromSeed34222_0, ordersFromSeed34222_1, ordersFromSeed34222_2, ordersFromSeed34222_3, ordersFromSeed34222_4, ordersFromSeed34222_5, ordersFromSeed34222_6, ordersFromSeed34222_7, ordersFromSeed34222_8]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
