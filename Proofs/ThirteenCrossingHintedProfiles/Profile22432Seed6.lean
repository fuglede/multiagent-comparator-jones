import Proofs.ThirteenCrossingHintedProfiles.Profile22432Last6_0
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Last6_1
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Last6_2
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Last6_3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem ordersFromSeed22432_6 : ordersFromReflectedSeeds 5 3 [2, 2, 4, 3, 2] seeds22432_6 =
    (orders22432.drop 23).take 26 := by
  change ordersFromReflectedLastSeeds 5 [2, 2, 4, 3, 2] (lastSeeds22432_6_0 ++ lastSeeds22432_6_1 ++ lastSeeds22432_6_2 ++ lastSeeds22432_6_3) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromLast22432_6_0, ordersFromLast22432_6_1, ordersFromLast22432_6_2, ordersFromLast22432_6_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
