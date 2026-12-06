import Proofs.ThirteenCrossingHintedProfiles.Profile33223Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33223_11_last_covered :
    (((rows33223_11.drop 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33223 r)).all finish33223) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
