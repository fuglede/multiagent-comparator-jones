import Proofs.ThirteenCrossingHintedProfiles.Profile22432Last5_0
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Last5_1
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Last5_2
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Last5_3

namespace Jones.ThirteenCrossing.HintedProfiles

theorem ordersFromSeed22432_5 : ordersFromReflectedSeeds 5 3 [2, 2, 4, 3, 2] seeds22432_5 =
    (orders22432.drop 9).take 14 := by
  change ordersFromReflectedLastSeeds 5 [2, 2, 4, 3, 2] (lastSeeds22432_5_0 ++ lastSeeds22432_5_1 ++ lastSeeds22432_5_2 ++ lastSeeds22432_5_3) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromLast22432_5_0, ordersFromLast22432_5_1, ordersFromLast22432_5_2, ordersFromLast22432_5_3]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
