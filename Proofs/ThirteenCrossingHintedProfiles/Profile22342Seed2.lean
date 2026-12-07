import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last2_0
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last2_1
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last2_2
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last2_3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem ordersFromSeed22342_2 : ordersFromReflectedSeeds 5 3 [2, 2, 3, 4, 2] seeds22342_2 =
    (orders22342.drop 0).take 0 := by
  change ordersFromReflectedLastSeeds 5 [2, 2, 3, 4, 2] (lastSeeds22342_2_0 ++ lastSeeds22342_2_1 ++ lastSeeds22342_2_2 ++ lastSeeds22342_2_3) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromLast22342_2_0, ordersFromLast22342_2_1, ordersFromLast22342_2_2, ordersFromLast22342_2_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
