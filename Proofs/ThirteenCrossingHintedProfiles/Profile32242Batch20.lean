import Proofs.ThirteenCrossingHintedProfiles.Profile32242Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32242_20_covered :
    ((rows32242_20.map Prod.fst).all fun r =>
      (remainingSignedPackedCandidates6 r (hints32242 r) (finish32242 r)).isEmpty) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
