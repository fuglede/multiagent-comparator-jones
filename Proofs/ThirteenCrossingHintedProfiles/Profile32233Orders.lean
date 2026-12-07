import Proofs.ThirteenCrossingHintedProfiles.Profile32233Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Seed1

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders32233_exact : ordersFor 5 [3, 2, 2, 3, 3] = orders32233 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds32233_exact, ordersFromReflectedSeeds_append, ordersFromSeed32233_0, ordersFromSeed32233_1]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
