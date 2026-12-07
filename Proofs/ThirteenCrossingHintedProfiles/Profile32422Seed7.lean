import Proofs.ThirteenCrossingHintedProfiles.Profile32422Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32422_7 : ordersFromReflectedSeeds 5 3 [3, 2, 4, 2, 2] seeds32422_7 =
    (orders32422.drop 35).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
