import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile652Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows652_16_covered :
    ((rows652_16.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (profileLoweringHints 3 r)).all finish652) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
