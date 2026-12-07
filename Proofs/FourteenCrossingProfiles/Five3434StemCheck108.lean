import Proofs.FourteenCrossingProfiles.Five3434OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3434

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck108 : ordersFromReflectedLastSeeds 4 [3,4,3,4] (fiveStemBatch [3,4,3,4] 108 12) =
    (orders.drop 6).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five3434
