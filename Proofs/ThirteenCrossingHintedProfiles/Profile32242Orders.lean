import Proofs.ThirteenCrossingHintedProfiles.Profile32242Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Seed1

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders32242_exact : ordersFor 5 [3, 2, 2, 4, 2] = orders32242 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds32242_exact, ordersFromReflectedSeeds_append, ordersFromSeed32242_0, ordersFromSeed32242_1]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
