import Proofs.ThirteenCrossingHintedProfiles.Profile23242LastSeeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromLast23242_2 : ordersFromReflectedLastSeeds 5 [2,3,2,4,2] lastSeeds23242_2 =
    orders23242 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
