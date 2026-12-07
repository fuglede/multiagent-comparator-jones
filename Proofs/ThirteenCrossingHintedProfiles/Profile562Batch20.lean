import Proofs.ThirteenCrossingHintedProfiles.Profile562Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile562Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows562_20_covered :
    ((rows562_20.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints562 r)).all finish562) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
