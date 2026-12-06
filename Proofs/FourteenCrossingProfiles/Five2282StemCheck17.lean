import Proofs.FourteenCrossingProfiles.Five2282OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2282

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck17 : ordersFromReflectedLastSeeds 4 [2,2,8,2] (fiveStemBatch [2,2,8,2] 17 3) =
    (orders.drop 3).take 5 := by decide +kernel

end Jones.FourteenCrossing.Five2282
