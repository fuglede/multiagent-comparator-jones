import Proofs.ThirteenCrossingHintedProfiles.Profile32422Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32422_17_covered :
    ((rows32422_17.map Prod.fst).all fun r =>
      (remainingSignedPackedCandidates6 r (hints32422 r) (finish32422 r)).isEmpty) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
