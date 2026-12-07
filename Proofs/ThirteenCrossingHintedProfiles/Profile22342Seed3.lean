import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last3_0
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last3_1
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last3_2
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last3_3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem ordersFromSeed22342_3 : ordersFromReflectedSeeds 5 3 [2, 2, 3, 4, 2] seeds22342_3 =
    (orders22342.drop 0).take 23 := by
  change ordersFromReflectedLastSeeds 5 [2, 2, 3, 4, 2] (lastSeeds22342_3_0 ++ lastSeeds22342_3_1 ++ lastSeeds22342_3_2 ++ lastSeeds22342_3_3) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromLast22342_3_0, ordersFromLast22342_3_1, ordersFromLast22342_3_2, ordersFromLast22342_3_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
