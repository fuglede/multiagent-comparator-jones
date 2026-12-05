import Proofs.ThirteenCrossingHintedProfiles.Profile22252Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Seed1

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders22252_exact : ordersFor 5 [2, 2, 2, 5, 2] = orders22252 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds22252_exact, ordersFromReflectedSeeds_append, ordersFromSeed22252_0, ordersFromSeed22252_1]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
