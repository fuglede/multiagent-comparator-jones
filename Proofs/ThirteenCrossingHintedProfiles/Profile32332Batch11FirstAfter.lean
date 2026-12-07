import Proofs.ThirteenCrossingHintedProfiles.Profile32332Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32332_11_first_covered_after :
    (signedPackedCandidates6WithSlotsPart (rows32332_11.map Prod.fst)[0]! (hints32332 (rows32332_11.map Prod.fst)[0]!)
      64 true).all finish32332 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
