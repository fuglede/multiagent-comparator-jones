import Proofs.ThirteenCrossingHintedProfiles.Profile42322Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows42322_1_covered :
    ((rows42322_1.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints42322 r)).all finish42322) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
