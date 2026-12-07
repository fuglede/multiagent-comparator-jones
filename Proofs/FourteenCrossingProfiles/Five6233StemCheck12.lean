import Proofs.FourteenCrossingProfiles.Five6233OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five6233

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck12 : ordersFromReflectedLastSeeds 4 [6,2,3,3] (fiveStemBatch [6,2,3,3] 12 3) =
    (orders.drop 12).take 29 := by decide +kernel

end Jones.FourteenCrossing.Five6233
