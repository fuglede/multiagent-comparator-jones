import Proofs.ThirteenCrossingHintedProfiles.Profile22432Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows22432_10_covered :
    ((rows22432_10.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints22432 r)).all finish22432) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
