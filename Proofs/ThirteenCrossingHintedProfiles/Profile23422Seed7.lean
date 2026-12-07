import Proofs.ThirteenCrossingHintedProfiles.Profile23422Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed23422_7 : ordersFromReflectedSeeds 5 3 [2, 3, 4, 2, 2] seeds23422_7 =
    (orders23422.drop 21).take 11 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
