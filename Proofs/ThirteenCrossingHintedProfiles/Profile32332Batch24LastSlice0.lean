import Proofs.ThirteenCrossingHintedProfiles.Profile32332Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32332_24_last_covered_slice0 :
    (signedPackedCandidates6WithSlotsSlice (rows32332_24.map Prod.fst)[1]! (hints32332 (rows32332_24.map Prod.fst)[1]!)
      64 0).all finish32332 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
