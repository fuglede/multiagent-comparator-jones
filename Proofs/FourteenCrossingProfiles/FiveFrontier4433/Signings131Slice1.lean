import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings131Inputs

namespace Jones.FourteenCrossing.FiveFrontier4433.Signings131Inputs

open AdjacentProjection BoundaryMatchingTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice1_checked :
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop 145).take 145) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433.Signings131Inputs
