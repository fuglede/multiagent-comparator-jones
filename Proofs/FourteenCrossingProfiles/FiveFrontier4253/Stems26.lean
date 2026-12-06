import Proofs.FourteenCrossingProfiles.FiveFrontier4253.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier4253

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems26_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (26, 1)
      (stemIndices (26, 1)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4253
