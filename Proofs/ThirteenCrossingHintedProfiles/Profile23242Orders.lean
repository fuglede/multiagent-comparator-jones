import Proofs.ThirteenCrossingHintedProfiles.Profile23242Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Seed2

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders23242_exact : ordersFor 5 [2, 3, 2, 4, 2] = orders23242 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds23242_exact, ordersFromReflectedSeeds_append, ordersFromSeed23242_0, ordersFromSeed23242_1, ordersFromSeed23242_2]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
