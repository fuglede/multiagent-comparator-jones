import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem batch292_2_checked :
    (batch292_2.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      (listedShortening shortenings292)) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
