import Proofs.ThirteenCrossingHintedProfiles.Profile535Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile535Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile535Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile535Seed3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders535_exact : ordersFor 3 [5, 3, 5] = orders535 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [5, 3, 5] (maximalRunSeeds [5, 3, 5] 2) = _
  simp only [seeds535_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed535_0, ordersFromSeed535_1, ordersFromSeed535_2, ordersFromSeed535_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
