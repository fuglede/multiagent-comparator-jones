import Proofs.FourteenCrossingProfiles.FiveFrontier4343.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier4343

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems55_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (55, 5)
      (stemIndices (55, 5)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4343
