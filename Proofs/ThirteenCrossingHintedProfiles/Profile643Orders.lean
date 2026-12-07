import Proofs.ThirteenCrossingHintedProfiles.Profile643Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile643Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile643Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile643Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile643Seed4

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders643_exact : ordersFor 3 [6, 4, 3] = orders643 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [6, 4, 3] (maximalRunSeeds [6, 4, 3] 2) = _
  simp only [seeds643_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed643_0, ordersFromSeed643_1, ordersFromSeed643_2, ordersFromSeed643_3, ordersFromSeed643_4]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
