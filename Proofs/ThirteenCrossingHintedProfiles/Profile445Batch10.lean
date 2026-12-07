import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile445Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows445_10_covered :
    ((rows445_10.map Prod.fst).all fun r =>
      (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all finish445) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
