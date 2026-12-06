import Proofs.ThirteenCrossingHintedProfiles.Profile23332Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows23332_20_first_covered :
    (((rows23332_20.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints23332 r)).all finish23332) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
