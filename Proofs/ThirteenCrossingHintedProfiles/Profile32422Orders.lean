import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed4
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed5
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed6
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed7
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seed8

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders32422_exact : ordersFor 5 [3, 2, 4, 2, 2] = orders32422 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds32422_exact, ordersFromReflectedSeeds_append, ordersFromSeed32422_0, ordersFromSeed32422_1, ordersFromSeed32422_2, ordersFromSeed32422_3, ordersFromSeed32422_4, ordersFromSeed32422_5, ordersFromSeed32422_6, ordersFromSeed32422_7, ordersFromSeed32422_8]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
