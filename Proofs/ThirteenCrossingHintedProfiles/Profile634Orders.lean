import Proofs.ThirteenCrossingHintedProfiles.Profile634Seed0
import Proofs.ThirteenCrossingHintedProfiles.Profile634Seed1
import Proofs.ThirteenCrossingHintedProfiles.Profile634Seed2

namespace Jones.ThirteenCrossing.HintedProfiles

theorem orders634_exact : ordersFor 3 [6, 3, 4] = orders634 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [6, 3, 4] (maximalRunSeeds [6, 3, 4] 2) = _
  simp only [seeds634_exact, ordersFromReflectedLastSeeds_append, ordersFromSeed634_0, ordersFromSeed634_1, ordersFromSeed634_2]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
