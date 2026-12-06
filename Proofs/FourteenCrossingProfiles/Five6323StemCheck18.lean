import Proofs.FourteenCrossingProfiles.Five6323OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five6323

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck18 : ordersFromReflectedLastSeeds 4 [6,3,2,3] (fiveStemBatch [6,3,2,3] 18 6) =
    (orders.drop 5).take 10 := by decide +kernel

end Jones.FourteenCrossing.Five6323
