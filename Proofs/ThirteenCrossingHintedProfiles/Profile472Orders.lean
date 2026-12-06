import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed7
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed8
import Proofs.ThirteenCrossingHintedProfiles.Profile472Seed9

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders472_exact : ordersFor 3 [4, 7, 2] = orders472 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [4, 7, 2] (maximalRunSeeds [4, 7, 2] 2) = _
  simp only [seeds472_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed472_0, ordersFromSeed472_1, ordersFromSeed472_2, ordersFromSeed472_3, ordersFromSeed472_4, ordersFromSeed472_5, ordersFromSeed472_6, ordersFromSeed472_7, ordersFromSeed472_8, ordersFromSeed472_9]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
