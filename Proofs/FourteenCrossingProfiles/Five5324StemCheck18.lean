import Proofs.FourteenCrossingProfiles.Five5324OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five5324

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck18 : ordersFromReflectedLastSeeds 4 [5,3,2,4] (fiveStemBatch [5,3,2,4] 18 6) =
    (orders.drop 4).take 6 := by decide +kernel

end Jones.FourteenCrossing.Five5324
