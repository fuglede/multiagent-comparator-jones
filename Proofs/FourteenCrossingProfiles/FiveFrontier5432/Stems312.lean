import Proofs.FourteenCrossingProfiles.FiveFrontier5432.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier5432

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems312_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (312, 12)
      (stemIndices (312, 12)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5432
