import Proofs.ThirteenCrossingHintedProfiles.Profile742Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed742_1 : ordersFromReflectedLastSeeds 3 [7, 4, 2] seeds742_1 =
    (orders742.drop 9).take 17 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
