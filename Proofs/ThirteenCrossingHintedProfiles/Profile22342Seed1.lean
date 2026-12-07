import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last1_0
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last1_1
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last1_2
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last1_3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem ordersFromSeed22342_1 : ordersFromReflectedSeeds 5 3 [2, 2, 3, 4, 2] seeds22342_1 =
    (orders22342.drop 0).take 0 := by
  change ordersFromReflectedLastSeeds 5 [2, 2, 3, 4, 2] (lastSeeds22342_1_0 ++ lastSeeds22342_1_1 ++ lastSeeds22342_1_2 ++ lastSeeds22342_1_3) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromLast22342_1_0, ordersFromLast22342_1_1, ordersFromLast22342_1_2, ordersFromLast22342_1_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
