import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seed6

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders24232_exact : ordersFor 5 [2, 4, 2, 3, 2] = orders24232 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds24232_exact, ordersFromReflectedSeeds_append, ordersFromSeed24232_0, ordersFromSeed24232_1, ordersFromSeed24232_2, ordersFromSeed24232_3, ordersFromSeed24232_4, ordersFromSeed24232_5, ordersFromSeed24232_6]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
