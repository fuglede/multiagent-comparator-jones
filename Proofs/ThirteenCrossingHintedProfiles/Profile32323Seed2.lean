import Proofs.ThirteenCrossingHintedProfiles.Profile32323Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32323_2 : ordersFromReflectedSeeds 5 3 [3, 2, 3, 2, 3] seeds32323_2 =
    (orders32323.drop 12).take 11 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
