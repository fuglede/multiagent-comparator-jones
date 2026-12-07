import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows23242_3_covered :
    ((rows23242_3.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (profileLoweringHints 5 r)).all finish23242) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
