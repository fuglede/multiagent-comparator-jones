import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed7
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seed8

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders23422_exact : ordersFor 5 [2, 3, 4, 2, 2] = orders23422 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds23422_exact, ordersFromReflectedSeeds_append, ordersFromSeed23422_0, ordersFromSeed23422_1, ordersFromSeed23422_2, ordersFromSeed23422_3, ordersFromSeed23422_4, ordersFromSeed23422_5, ordersFromSeed23422_6, ordersFromSeed23422_7, ordersFromSeed23422_8]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
