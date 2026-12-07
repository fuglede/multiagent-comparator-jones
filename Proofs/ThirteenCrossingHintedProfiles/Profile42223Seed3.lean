import Proofs.ThirteenCrossingHintedProfiles.Profile42223Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed42223_3 : ordersFromReflectedSeeds 5 3 [4, 2, 2, 2, 3] seeds42223_3 =
    (orders42223.drop 0).take 10 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
