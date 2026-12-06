import Proofs.ThirteenCrossingHintedProfiles.Profile42232Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Seed1

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders42232_exact : ordersFor 5 [4, 2, 2, 3, 2] = orders42232 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds42232_exact, ordersFromReflectedSeeds_append, ordersFromSeed42232_0, ordersFromSeed42232_1]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
