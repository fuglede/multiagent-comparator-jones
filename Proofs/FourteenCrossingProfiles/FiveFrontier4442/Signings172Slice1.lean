import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings172Inputs

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings172Inputs

open AdjacentProjection BoundaryMatchingTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice1_checked :
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop 170).take 170) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings172Inputs
