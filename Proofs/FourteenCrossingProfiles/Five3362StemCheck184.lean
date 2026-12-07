import Proofs.FourteenCrossingProfiles.Five3362StemCache
import Proofs.FourteenCrossingProfiles.Five3362OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five3362LastTraces

namespace Jones.FourteenCrossing.Five3362

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck184 : ordersFromReflectedLastSeeds 4 [3,3,6,2] (fiveStemBatch [3,3,6,2] 184 8) =
    (orders.drop 463).take 54 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq, fiveStemBatch, stemTable_eq]
  decide +kernel

end Jones.FourteenCrossing.Five3362
