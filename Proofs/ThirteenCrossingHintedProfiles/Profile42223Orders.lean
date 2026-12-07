import Proofs.ThirteenCrossingHintedProfiles.Profile42223Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Seed3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders42223_exact : ordersFor 5 [4, 2, 2, 2, 3] = orders42223 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds42223_exact, ordersFromReflectedSeeds_append, ordersFromSeed42223_0, ordersFromSeed42223_1, ordersFromSeed42223_2, ordersFromSeed42223_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
