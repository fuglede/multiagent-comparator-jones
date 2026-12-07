import Proofs.ThirteenCrossingHintedProfiles.Profile373Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed373_6_part2 : ordersFromReflectedLastSeeds 3 [3, 7, 3] ((seeds373_6.drop 2).take 1) =
    (orders373.drop 155).take 66 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
