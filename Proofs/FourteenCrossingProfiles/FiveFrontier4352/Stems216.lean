import Proofs.FourteenCrossingProfiles.FiveFrontier4352.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier4352

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems216_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (216, 6)
      (stemIndices (216, 6)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4352
