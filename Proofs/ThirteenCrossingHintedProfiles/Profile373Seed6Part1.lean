import Proofs.ThirteenCrossingHintedProfiles.Profile373Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed373_6_part1 : ordersFromReflectedLastSeeds 3 [3, 7, 3] ((seeds373_6.drop 1).take 1) =
    (orders373.drop 114).take 41 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
