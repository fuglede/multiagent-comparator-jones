import Proofs.ThirteenCrossingHintedProfiles.Profile445Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed445_1 : ordersFromReflectedLastSeeds 3 [4, 4, 5] seeds445_1 =
    (orders445.drop 0).take 18 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
