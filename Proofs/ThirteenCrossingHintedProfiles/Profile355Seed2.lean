import Proofs.ThirteenCrossingHintedProfiles.ReflectedSeeds
import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem seed355_2_orders :
    ordersFromReflectedLastSeeds 3 [3, 5, 5] seeds355_2 = [order355_2,order355_3,order355_4,order355_5,order355_6,order355_7,order355_8,order355_9,order355_10,order355_11] := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
