import Proofs.FourteenCrossingProfiles.Five2462OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2462LastTraces
import Proofs.FourteenCrossingProfiles.Five2462StemCache

namespace Jones.FourteenCrossing.Five2462

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck520 : ordersFromReflectedLastSeeds 4 [2,4,6,2] (fiveStemBatch [2,4,6,2] 520 8) =
    (orders.drop 65).take 19 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq, fiveStemBatch, stemTable_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2462
