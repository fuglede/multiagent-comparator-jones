import Proofs.FourteenCrossingProfiles.Five3245OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3245

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck8 : ordersFromReflectedLastSeeds 4 [3,2,4,5] (fiveStemBatch [3,2,4,5] 8 2) =
    (orders.drop 2).take 3 := by decide +kernel

end Jones.FourteenCrossing.Five3245
