import Proofs.ThirteenCrossingHintedProfiles.Profile445Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed445_2 : ordersFromReflectedLastSeeds 3 [4, 4, 5] seeds445_2 =
    (orders445.drop 18).take 6 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
