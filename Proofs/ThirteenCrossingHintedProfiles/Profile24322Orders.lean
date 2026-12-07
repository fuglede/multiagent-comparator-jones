import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed7
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed8
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed9
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed10
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed11

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders24322_exact : ordersFor 5 [2, 4, 3, 2, 2] = orders24322 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds24322_exact, ordersFromReflectedSeeds_append, ordersFromSeed24322_0, ordersFromSeed24322_1, ordersFromSeed24322_2, ordersFromSeed24322_3, ordersFromSeed24322_4, ordersFromSeed24322_5, ordersFromSeed24322_6, ordersFromSeed24322_7, ordersFromSeed24322_8, ordersFromSeed24322_9, ordersFromSeed24322_10, ordersFromSeed24322_11]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
