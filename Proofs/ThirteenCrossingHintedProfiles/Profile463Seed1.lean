import Proofs.ThirteenCrossingHintedProfiles.Profile463Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed463_1 : ordersFromReflectedLastSeeds 3 [4, 6, 3] seeds463_1 =
    (orders463.drop 1).take 15 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
