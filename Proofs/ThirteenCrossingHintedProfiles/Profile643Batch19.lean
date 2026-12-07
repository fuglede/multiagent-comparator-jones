import Proofs.ThirteenCrossingHintedProfiles.Profile643Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile643Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows643_19_covered :
    ((rows643_19.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints643 r)).all finish643) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
