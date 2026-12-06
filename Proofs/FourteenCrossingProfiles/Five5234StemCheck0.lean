import Proofs.FourteenCrossingProfiles.Five5234OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five5234

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck0 : ordersFromReflectedLastSeeds 4 [5,2,3,4] (fiveStemBatch [5,2,3,4] 0 3) =
    (orders.drop 0).take 2 := by decide +kernel

end Jones.FourteenCrossing.Five5234
