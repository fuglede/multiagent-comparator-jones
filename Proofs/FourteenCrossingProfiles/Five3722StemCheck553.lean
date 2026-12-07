import Proofs.FourteenCrossingProfiles.Five3722OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3722

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck553 : ordersFromReflectedLastSeeds 4 [3,7,2,2] (fiveStemBatch [3,7,2,2] 553 7) =
    (orders.drop 178).take 12 := by decide +kernel

end Jones.FourteenCrossing.Five3722
