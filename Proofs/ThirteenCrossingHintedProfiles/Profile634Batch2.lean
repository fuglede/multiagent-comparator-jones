import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile634Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows634_2_covered :
    ((rows634_2.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (profileLoweringHints 3 r)).all finish634) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
