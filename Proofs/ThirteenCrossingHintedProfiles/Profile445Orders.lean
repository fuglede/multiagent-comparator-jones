import Proofs.ThirteenCrossingHintedProfiles.Profile445Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile445Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile445Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile445Seed3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders445_exact : ordersFor 3 [4, 4, 5] = orders445 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [4, 4, 5] (maximalRunSeeds [4, 4, 5] 2) = _
  simp only [seeds445_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed445_0, ordersFromSeed445_1, ordersFromSeed445_2, ordersFromSeed445_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
