import Proofs.FourteenCrossingProfiles.Five2282OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2282

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck30 : ordersFromReflectedLastSeeds 4 [2,2,8,2] (fiveStemBatch [2,2,8,2] 30 2) =
    (orders.drop 20).take 6 := by decide +kernel

end Jones.FourteenCrossing.Five2282
