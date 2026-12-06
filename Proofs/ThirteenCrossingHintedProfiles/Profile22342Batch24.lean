import Proofs.ThirteenCrossingHintedProfiles.Profile22342Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows22342_24_covered :
    ((rows22342_24.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints22342 r)).all finish22342) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
