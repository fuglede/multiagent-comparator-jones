import Proofs.ThirteenCrossingHintedProfiles.Profile42322Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed42322_3 : ordersFromReflectedSeeds 5 3 [4, 2, 3, 2, 2] seeds42322_3 =
    (orders42322.drop 15).take 10 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
