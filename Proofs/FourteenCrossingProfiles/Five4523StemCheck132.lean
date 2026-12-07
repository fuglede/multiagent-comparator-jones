import Proofs.FourteenCrossingProfiles.Five4523OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five4523

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck132 : ordersFromReflectedLastSeeds 4 [4,5,2,3] (fiveStemBatch [4,5,2,3] 132 12) =
    (orders.drop 33).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five4523
