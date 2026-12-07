import Proofs.ThirteenCrossingHintedProfiles.Profile43222Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Seed2
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Seed3
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Seed4

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders43222_exact : ordersFor 5 [4, 3, 2, 2, 2] = orders43222 := by
  rw [ordersFor_eq_reflectedSeeds 5 3 _ (by decide) (by decide)]
  simp only [seeds43222_exact, ordersFromReflectedSeeds_append, ordersFromSeed43222_0, ordersFromSeed43222_1, ordersFromSeed43222_2, ordersFromSeed43222_3, ordersFromSeed43222_4]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
