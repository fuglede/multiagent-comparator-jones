import Proofs.ThirteenCrossingHintedProfiles.Profile742Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed742_0 : ordersFromReflectedLastSeeds 3 [7, 4, 2] seeds742_0 =
    (orders742.drop 0).take 9 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
