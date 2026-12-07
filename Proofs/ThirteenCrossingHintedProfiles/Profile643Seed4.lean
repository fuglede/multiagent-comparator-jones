import Proofs.ThirteenCrossingHintedProfiles.Profile643Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed643_4 : ordersFromReflectedLastSeeds 3 [6, 4, 3] seeds643_4 =
    (orders643.drop 94).take 43 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
