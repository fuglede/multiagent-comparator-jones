import Proofs.ThirteenCrossingHintedProfiles.Profile445Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed445_0 : ordersFromReflectedLastSeeds 3 [4, 4, 5] seeds445_0 =
    (orders445.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
