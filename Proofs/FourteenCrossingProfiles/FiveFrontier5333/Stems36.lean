import Proofs.FourteenCrossingProfiles.FiveFrontier5333.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier5333

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems36_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (36, 9)
      (stemIndices (36, 9)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5333
