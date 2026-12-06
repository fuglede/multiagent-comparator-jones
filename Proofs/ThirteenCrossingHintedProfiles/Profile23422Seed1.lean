import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed23422_1 : ordersFromReflectedSeeds 5 3 [2, 3, 4, 2, 2] seeds23422_1 =
    (orders23422.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
