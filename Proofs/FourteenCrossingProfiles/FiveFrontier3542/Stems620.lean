import Proofs.FourteenCrossingProfiles.FiveFrontier3542.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier3542

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems620_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (620, 5)
      (stemIndices (620, 5)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
