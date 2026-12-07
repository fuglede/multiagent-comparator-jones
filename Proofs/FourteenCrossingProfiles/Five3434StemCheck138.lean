import Proofs.FourteenCrossingProfiles.Five3434OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3434

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck138 : ordersFromReflectedLastSeeds 4 [3,4,3,4] (fiveStemBatch [3,4,3,4] 138 6) =
    (orders.drop 15).take 1 := by decide +kernel

end Jones.FourteenCrossing.Five3434
