import Proofs.ThirteenCrossingHintedProfiles.Profile463Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed463_4 : ordersFromReflectedLastSeeds 3 [4, 6, 3] seeds463_4 =
    (orders463.drop 72).take 58 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
