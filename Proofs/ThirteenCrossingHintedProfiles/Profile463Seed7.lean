import Proofs.ThirteenCrossingHintedProfiles.Profile463Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed463_7 : ordersFromReflectedLastSeeds 3 [4, 6, 3] seeds463_7 =
    (orders463.drop 250).take 47 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
