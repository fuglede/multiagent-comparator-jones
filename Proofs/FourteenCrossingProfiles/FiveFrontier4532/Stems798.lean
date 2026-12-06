import Proofs.FourteenCrossingProfiles.FiveFrontier4532.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier4532

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems798_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (798, 14)
      (stemIndices (798, 14)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4532
