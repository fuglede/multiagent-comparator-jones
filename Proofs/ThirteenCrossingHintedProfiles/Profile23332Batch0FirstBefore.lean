import Proofs.ThirteenCrossingHintedProfiles.Profile23332Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows23332_0_first_covered_before :
    (signedPackedCandidates6WithSlotsPart (rows23332_0.map Prod.fst)[0]! (hints23332 (rows23332_0.map Prod.fst)[0]!)
      256 false).all finish23332 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
