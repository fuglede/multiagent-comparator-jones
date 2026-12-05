import Proofs.ThirteenCrossingHintedProfiles.ReflectedSeeds
import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem seed283_2_orders :
    ordersFromReflectedLastSeeds 3 [2, 8, 3] seeds283_2 = [order283_0,order283_1,order283_2,order283_3,order283_4,order283_5,order283_6,order283_7,order283_8] := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
