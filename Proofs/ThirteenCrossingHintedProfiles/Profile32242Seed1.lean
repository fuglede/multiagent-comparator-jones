import Proofs.ThirteenCrossingHintedProfiles.Profile32242Last1_0
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Last1_1

namespace Jones.ThirteenCrossing.HintedProfiles

theorem ordersFromSeed32242_1 : ordersFromReflectedSeeds 5 3 [3, 2, 2, 4, 2] seeds32242_1 =
    (orders32242.drop 0).take 47 := by
  change ordersFromReflectedLastSeeds 5 [3, 2, 2, 4, 2] (lastSeeds32242_1_0 ++ lastSeeds32242_1_1) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromLast32242_1_0, ordersFromLast32242_1_1]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
