import Proofs.FourteenCrossingProfiles.FiveFrontier4352.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier4352

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems114_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (114, 6)
      (stemIndices (114, 6)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4352
