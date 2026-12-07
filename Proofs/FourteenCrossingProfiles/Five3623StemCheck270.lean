import Proofs.FourteenCrossingProfiles.Five3623OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3623

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck270 : ordersFromReflectedLastSeeds 4 [3,6,2,3] (fiveStemBatch [3,6,2,3] 270 9) =
    (orders.drop 23).take 6 := by decide +kernel

end Jones.FourteenCrossing.Five3623
