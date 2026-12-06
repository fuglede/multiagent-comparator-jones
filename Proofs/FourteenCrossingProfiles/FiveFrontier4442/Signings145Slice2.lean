import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings145Inputs

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings145Inputs

open AdjacentProjection BoundaryMatchingTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice2_checked :
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop 340).take 155) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings145Inputs
