import Proofs.ThirteenCrossingHintedProfiles.Profile23332Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows23332_2_last_covered_before :
    (signedPackedCandidates6WithSlotsPart (rows23332_2.map Prod.fst)[1]! (hints23332 (rows23332_2.map Prod.fst)[1]!)
      256 false).all finish23332 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
