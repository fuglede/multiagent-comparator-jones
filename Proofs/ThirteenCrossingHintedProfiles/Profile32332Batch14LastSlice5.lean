import Proofs.ThirteenCrossingHintedProfiles.Profile32332Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32332_14_last_covered_slice5 :
    (signedPackedCandidates6WithSlotsSlice (rows32332_14.map Prod.fst)[1]! (hints32332 (rows32332_14.map Prod.fst)[1]!)
      64 5).all finish32332 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
