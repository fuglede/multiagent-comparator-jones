import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed7
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed8
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed9

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders23332_exact : ordersFor 5 [2, 3, 3, 3, 2] = orders23332 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds23332_exact, ordersFromReflectedSeeds_append, ordersFromSeed23332_0, ordersFromSeed23332_1, ordersFromSeed23332_2, ordersFromSeed23332_3, ordersFromSeed23332_4, ordersFromSeed23332_5, ordersFromSeed23332_6, ordersFromSeed23332_7, ordersFromSeed23332_8, ordersFromSeed23332_9]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
