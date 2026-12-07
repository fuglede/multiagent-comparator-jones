import Proofs.FourteenCrossingProfiles.Five5252OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five5252

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck25 : ordersFromReflectedLastSeeds 4 [5,2,5,2] (fiveStemBatch [5,2,5,2] 25 5) =
    (orders.drop 73).take 19 := by decide +kernel

end Jones.FourteenCrossing.Five5252
