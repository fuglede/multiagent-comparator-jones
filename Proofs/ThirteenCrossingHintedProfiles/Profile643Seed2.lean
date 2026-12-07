import Proofs.ThirteenCrossingHintedProfiles.Profile643Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed643_2 : ordersFromReflectedLastSeeds 3 [6, 4, 3] seeds643_2 =
    (orders643.drop 29).take 45 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
