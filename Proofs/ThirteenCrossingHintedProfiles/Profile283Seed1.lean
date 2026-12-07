import Proofs.ThirteenCrossingHintedProfiles.ReflectedSeeds
import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem seed283_1_orders :
    ordersFromReflectedLastSeeds 3 [2, 8, 3] seeds283_1 = [] := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
