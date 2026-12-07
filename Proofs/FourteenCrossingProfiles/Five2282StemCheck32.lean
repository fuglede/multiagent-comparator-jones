import Proofs.FourteenCrossingProfiles.Five2282OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2282

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck32 : ordersFromReflectedLastSeeds 4 [2,2,8,2] (fiveStemBatch [2,2,8,2] 32 1) =
    (orders.drop 26).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five2282
