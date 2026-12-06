import Proofs.ThirteenCrossingHintedProfiles.Profile382Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile382Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows382_18_covered :
    ((rows382_18.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints382 r)).all finish382) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
