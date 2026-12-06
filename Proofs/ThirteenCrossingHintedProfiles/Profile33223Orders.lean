import Proofs.ThirteenCrossingHintedProfiles.Profile33223Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Seed4

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders33223_exact : ordersFor 5 [3, 3, 2, 2, 3] = orders33223 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds33223_exact, ordersFromReflectedSeeds_append, ordersFromSeed33223_0, ordersFromSeed33223_1, ordersFromSeed33223_2, ordersFromSeed33223_3, ordersFromSeed33223_4]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
