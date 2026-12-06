import Proofs.ThirteenCrossingHintedProfiles.Profile42232Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows42232_5_covered :
    ((rows42232_5.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints42232 r)).all finish42232) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
