import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32422_6 : ordersFromReflectedSeeds 5 3 [3, 2, 4, 2, 2] seeds32422_6 =
    (orders32422.drop 23).take 12 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
