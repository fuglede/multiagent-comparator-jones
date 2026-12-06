import Proofs.FourteenCrossingProfiles.FiveFrontier3533.Signings39Inputs

namespace Jones.FourteenCrossing.FiveFrontier3533.Signings39Inputs

open AdjacentProjection BoundaryMatchingTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice3_checked :
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop 723).take 241) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3533.Signings39Inputs
