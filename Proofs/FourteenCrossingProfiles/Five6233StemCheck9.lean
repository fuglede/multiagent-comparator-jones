import Proofs.FourteenCrossingProfiles.Five6233OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five6233

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck9 : ordersFromReflectedLastSeeds 4 [6,2,3,3] (fiveStemBatch [6,2,3,3] 9 3) =
    (orders.drop 12).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five6233
