import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last4_0
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last4_1
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last4_2
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last4_3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem ordersFromSeed22342_4 : ordersFromReflectedSeeds 5 3 [2, 2, 3, 4, 2] seeds22342_4 =
    (orders22342.drop 23).take 40 := by
  change ordersFromReflectedLastSeeds 5 [2, 2, 3, 4, 2] (lastSeeds22342_4_0 ++ lastSeeds22342_4_1 ++ lastSeeds22342_4_2 ++ lastSeeds22342_4_3) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromLast22342_4_0, ordersFromLast22342_4_1, ordersFromLast22342_4_2, ordersFromLast22342_4_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
