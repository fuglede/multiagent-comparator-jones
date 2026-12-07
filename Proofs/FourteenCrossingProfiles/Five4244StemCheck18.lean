import Proofs.FourteenCrossingProfiles.Five4244OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five4244

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck18 : ordersFromReflectedLastSeeds 4 [4,2,4,4] (fiveStemBatch [4,2,4,4] 18 2) =
    (orders.drop 106).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five4244
