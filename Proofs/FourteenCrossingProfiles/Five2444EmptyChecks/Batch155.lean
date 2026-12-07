import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2444

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem empty155 : ordersFromReflectedLastSeeds 4 [2,4,4,4] (fiveStemBatch [2,4,4,4] 155 15) = [] := by
  decide +kernel

end Jones.FourteenCrossing.Five2444
