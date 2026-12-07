import Proofs.FourteenCrossingProfiles.Five5234OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five5234

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck5 : ordersFromReflectedLastSeeds 4 [5,2,3,4] (fiveStemBatch [5,2,3,4] 5 3) =
    (orders.drop 28).take 6 := by decide +kernel

end Jones.FourteenCrossing.Five5234
