import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3335

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem empty14 : ordersFromReflectedLastSeeds 4 [3,3,3,5] (fiveStemBatch [3,3,3,5] 14 7) = [] := by
  decide +kernel

end Jones.FourteenCrossing.Five3335
