import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2444

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem empty170 : ordersFromReflectedLastSeeds 4 [2,4,4,4] (fiveStemBatch [2,4,4,4] 170 16) = [] := by
  decide +kernel

end Jones.FourteenCrossing.Five2444
