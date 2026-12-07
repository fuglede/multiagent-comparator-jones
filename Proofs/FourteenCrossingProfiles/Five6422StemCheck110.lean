import Proofs.FourteenCrossingProfiles.Five6422OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five6422

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck110 : ordersFromReflectedLastSeeds 4 [6,4,2,2] (fiveStemBatch [6,4,2,2] 110 11) =
    (orders.drop 35).take 12 := by decide +kernel

end Jones.FourteenCrossing.Five6422
