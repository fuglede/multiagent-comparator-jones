import Proofs.FourteenCrossingProfiles.Five2633OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2633

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck240 : ordersFromReflectedLastSeeds 4 [2,6,3,3] (fiveStemBatch [2,6,3,3] 240 24) =
    (orders.drop 0).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five2633
