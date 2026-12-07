import Proofs.ThirteenCrossingHintedProfiles.Profile24322Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows24322_21_covered :
    ((rows24322_21.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints24322 r)).all finish24322) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
