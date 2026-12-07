import Proofs.ThirteenCrossingHintedProfiles.Profile364Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile364Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile364Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile364Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile364Seed4

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders364_exact : ordersFor 3 [3, 6, 4] = orders364 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [3, 6, 4] (maximalRunSeeds [3, 6, 4] 2) = _
  simp only [seeds364_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed364_0, ordersFromSeed364_1, ordersFromSeed364_2, ordersFromSeed364_3, ordersFromSeed364_4]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
