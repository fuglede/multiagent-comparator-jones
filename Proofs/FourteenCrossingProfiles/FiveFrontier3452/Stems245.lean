import Proofs.FourteenCrossingProfiles.FiveFrontier3452.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier3452

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems245_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (245, 5)
      (stemIndices (245, 5)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452
