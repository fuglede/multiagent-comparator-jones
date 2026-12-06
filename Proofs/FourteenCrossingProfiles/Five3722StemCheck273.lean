import Proofs.FourteenCrossingProfiles.Five3722OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3722

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck273 : ordersFromReflectedLastSeeds 4 [3,7,2,2] (fiveStemBatch [3,7,2,2] 273 7) =
    (orders.drop 30).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five3722
