import Proofs.ThirteenCrossingHintedProfiles.Profile544Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile544Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows544_27_covered :
    ((rows544_27.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints544 r)).all finish544) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
