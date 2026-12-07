import Proofs.FourteenCrossingProfiles.FiveFrontier3533.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier3533

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems441_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (441, 7)
      (stemIndices (441, 7)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3533
