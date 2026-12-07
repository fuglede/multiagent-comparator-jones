import Proofs.ThirteenCrossingHintedProfiles.Profile445Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed445_3 : ordersFromReflectedLastSeeds 3 [4, 4, 5] seeds445_3 =
    (orders445.drop 24).take 34 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
