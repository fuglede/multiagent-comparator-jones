import Proofs.ThirteenCrossingHintedProfiles.Profile32332Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32332_21_first_covered :
    (((rows32332_21.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
