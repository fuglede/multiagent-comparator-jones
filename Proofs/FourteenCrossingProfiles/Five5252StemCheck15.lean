import Proofs.FourteenCrossingProfiles.Five5252OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five5252

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck15 : ordersFromReflectedLastSeeds 4 [5,2,5,2] (fiveStemBatch [5,2,5,2] 15 5) =
    (orders.drop 46).take 3 := by decide +kernel

end Jones.FourteenCrossing.Five5252
