import Proofs.FourteenCrossingProfiles.Five5324OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five5324

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck0 : ordersFromReflectedLastSeeds 4 [5,3,2,4] (fiveStemBatch [5,3,2,4] 0 6) =
    (orders.drop 0).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five5324
