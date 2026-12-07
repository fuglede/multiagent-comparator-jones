import Proofs.ThirteenCrossingHintedProfiles.Profile643Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed643_0 : ordersFromReflectedLastSeeds 3 [6, 4, 3] seeds643_0 =
    (orders643.drop 0).take 4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
