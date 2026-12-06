import Proofs.ThirteenCrossingHintedProfiles.Profile34222Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows34222_18_first_covered :
    (((rows34222_18.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints34222 r)).all finish34222) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
