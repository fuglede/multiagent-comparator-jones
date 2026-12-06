import Proofs.FourteenCrossingProfiles.Five6323OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five6323

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck24 : ordersFromReflectedLastSeeds 4 [6,3,2,3] (fiveStemBatch [6,3,2,3] 24 6) =
    (orders.drop 15).take 10 := by decide +kernel

end Jones.FourteenCrossing.Five6323
