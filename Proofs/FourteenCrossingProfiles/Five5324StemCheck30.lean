import Proofs.FourteenCrossingProfiles.Five5324OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five5324

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck30 : ordersFromReflectedLastSeeds 4 [5,3,2,4] (fiveStemBatch [5,3,2,4] 30 6) =
    (orders.drop 34).take 18 := by decide +kernel

end Jones.FourteenCrossing.Five5324
