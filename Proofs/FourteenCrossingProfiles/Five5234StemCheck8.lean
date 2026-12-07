import Proofs.FourteenCrossingProfiles.Five5234OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five5234

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck8 : ordersFromReflectedLastSeeds 4 [5,2,3,4] (fiveStemBatch [5,2,3,4] 8 1) =
    (orders.drop 34).take 13 := by decide +kernel

end Jones.FourteenCrossing.Five5234
