import Proofs.ThirteenCrossingHintedProfiles.Profile43222Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows43222_4_covered :
    ((rows43222_4.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints43222 r)).all finish43222) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
