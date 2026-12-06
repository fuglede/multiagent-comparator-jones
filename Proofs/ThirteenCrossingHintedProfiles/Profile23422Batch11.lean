import Proofs.ThirteenCrossingHintedProfiles.Profile23422Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows23422_11_covered :
    ((rows23422_11.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints23422 r)).all finish23422) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
