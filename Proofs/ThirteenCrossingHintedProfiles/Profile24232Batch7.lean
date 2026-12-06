import Proofs.ThirteenCrossingHintedProfiles.Profile24232Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows24232_7_covered :
    ((rows24232_7.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints24232 r)).all finish24232) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
