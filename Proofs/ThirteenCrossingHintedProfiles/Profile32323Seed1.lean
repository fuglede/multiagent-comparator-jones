import Proofs.ThirteenCrossingHintedProfiles.Profile32323Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32323_1 : ordersFromReflectedSeeds 5 3 [3, 2, 3, 2, 3] seeds32323_1 =
    (orders32323.drop 2).take 10 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
