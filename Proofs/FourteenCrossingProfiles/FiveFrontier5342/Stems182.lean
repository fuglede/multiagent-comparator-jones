import Proofs.FourteenCrossingProfiles.FiveFrontier5342.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier5342

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems182_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (182, 7)
      (stemIndices (182, 7)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5342
