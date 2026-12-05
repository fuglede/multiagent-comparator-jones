import Proofs.ThirteenCrossingHintedProfiles.Profile652Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile652Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile652Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile652Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile652Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile652Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile652Seed6

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders652_exact : ordersFor 3 [6, 5, 2] = orders652 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [6, 5, 2] (maximalRunSeeds [6, 5, 2] 2) = _
  simp only [seeds652_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed652_0, ordersFromSeed652_1, ordersFromSeed652_2, ordersFromSeed652_3, ordersFromSeed652_4, ordersFromSeed652_5, ordersFromSeed652_6]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
