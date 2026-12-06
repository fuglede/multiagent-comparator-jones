import Proofs.ThirteenCrossingHintedProfiles.Profile32233Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32233_14_first_covered :
    (((rows32233_14.take 1).map Prod.fst).all fun r =>
      (remainingSignedPackedCandidates6 r (hints32233 r) (finish32233 r)).isEmpty) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
