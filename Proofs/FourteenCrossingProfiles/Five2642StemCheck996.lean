import Proofs.FourteenCrossingProfiles.Five2642StemCache
import Proofs.FourteenCrossingProfiles.Five2642OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2642LastTraces

namespace Jones.FourteenCrossing.Five2642

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck996 : ordersFromReflectedLastSeeds 4 [2,6,4,2] (fiveStemBatch [2,6,4,2] 996 12) =
    (orders.drop 361).take 22 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq, fiveStemBatch, stemTable_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2642
