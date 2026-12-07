import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed34222_3 : ordersFromReflectedSeeds 5 3 [3, 4, 2, 2, 2] seeds34222_3 =
    (orders34222.drop 10).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
