import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile742Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows742_13_covered :
    ((rows742_13.map Prod.fst).all fun r =>
      (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all finish742) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
