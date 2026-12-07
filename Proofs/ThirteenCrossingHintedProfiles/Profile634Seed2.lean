import Proofs.ThirteenCrossingHintedProfiles.Profile634Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed634_2 : ordersFromReflectedLastSeeds 3 [6, 3, 4] seeds634_2 =
    (orders634.drop 22).take 16 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
