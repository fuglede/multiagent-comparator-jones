import Proofs.FourteenCrossingProfiles.Five2633OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2633

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck348 : ordersFromReflectedLastSeeds 4 [2,6,3,3] (fiveStemBatch [2,6,3,3] 348 12) =
    (orders.drop 2).take 2 := by decide +kernel

end Jones.FourteenCrossing.Five2633
