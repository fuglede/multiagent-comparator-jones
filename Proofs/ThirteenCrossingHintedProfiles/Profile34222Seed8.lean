import Proofs.ThirteenCrossingHintedProfiles.Profile34222Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed34222_8 : ordersFromReflectedSeeds 5 3 [3, 4, 2, 2, 2] seeds34222_8 =
    (orders34222.drop 36).take 12 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
