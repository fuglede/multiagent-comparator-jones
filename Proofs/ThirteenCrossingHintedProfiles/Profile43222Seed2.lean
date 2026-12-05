import Proofs.ThirteenCrossingHintedProfiles.Profile43222Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed43222_2 : ordersFromReflectedSeeds 5 3 [4, 3, 2, 2, 2] seeds43222_2 =
    (orders43222.drop 8).take 4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
