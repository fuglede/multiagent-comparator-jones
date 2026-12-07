import Proofs.FourteenCrossingProfiles.Five3722OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3722

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck518 : ordersFromReflectedLastSeeds 4 [3,7,2,2] (fiveStemBatch [3,7,2,2] 518 14) =
    (orders.drop 129).take 17 := by decide +kernel

end Jones.FourteenCrossing.Five3722
