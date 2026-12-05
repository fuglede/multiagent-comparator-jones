import Proofs.ThirteenCrossingHintedProfiles.ReflectedSeeds
import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem seed355_1_orders :
    ordersFromReflectedLastSeeds 3 [3, 5, 5] seeds355_1 = [order355_1] := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
