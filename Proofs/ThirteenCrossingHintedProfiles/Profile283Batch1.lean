import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem batch283_1_checked :
    (batch283_1.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      (listedShortening shortenings283)) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
