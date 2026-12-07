import Proofs.ThirteenCrossingHintedProfiles.Profile42322Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Seed3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders42322_exact : ordersFor 5 [4, 2, 3, 2, 2] = orders42322 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds42322_exact, ordersFromReflectedSeeds_append, ordersFromSeed42322_0, ordersFromSeed42322_1, ordersFromSeed42322_2, ordersFromSeed42322_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
