import Proofs.FourteenCrossingProfiles.FiveFrontier4343.Signings1Inputs

namespace Jones.FourteenCrossing.FiveFrontier4343.Signings1Inputs

open AdjacentProjection BoundaryMatchingTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice2_checked :
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop 486).take 243) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4343.Signings1Inputs
