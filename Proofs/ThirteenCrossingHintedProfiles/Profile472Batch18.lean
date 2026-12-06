import Proofs.ThirteenCrossingHintedProfiles.Profile472Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile472Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows472_18_covered :
    ((rows472_18.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints472 r)).all finish472) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
