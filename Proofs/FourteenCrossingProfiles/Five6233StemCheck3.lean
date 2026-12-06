import Proofs.FourteenCrossingProfiles.Five6233OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five6233

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck3 : ordersFromReflectedLastSeeds 4 [6,2,3,3] (fiveStemBatch [6,2,3,3] 3 3) =
    (orders.drop 0).take 12 := by decide +kernel

end Jones.FourteenCrossing.Five6233
