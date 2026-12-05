import Proofs.ThirteenCrossingHintedProfiles.Profile42322Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed42322_2 : ordersFromReflectedSeeds 5 3 [4, 2, 3, 2, 2] seeds42322_2 =
    (orders42322.drop 5).take 10 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
