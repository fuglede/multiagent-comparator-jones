import Proofs.FourteenCrossingProfiles.Five3623OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3623

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck297 : ordersFromReflectedLastSeeds 4 [3,6,2,3] (fiveStemBatch [3,6,2,3] 297 9) =
    (orders.drop 60).take 10 := by decide +kernel

end Jones.FourteenCrossing.Five3623
