import Proofs.ThirteenCrossingHintedProfiles.Profile463Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed463_5 : ordersFromReflectedLastSeeds 3 [4, 6, 3] seeds463_5 =
    (orders463.drop 130).take 36 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
