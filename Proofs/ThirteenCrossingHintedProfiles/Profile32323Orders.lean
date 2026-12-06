import Proofs.ThirteenCrossingHintedProfiles.Profile32323Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Seed2

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders32323_exact : ordersFor 5 [3, 2, 3, 2, 3] = orders32323 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds32323_exact, ordersFromReflectedSeeds_append, ordersFromSeed32323_0, ordersFromSeed32323_1, ordersFromSeed32323_2]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
