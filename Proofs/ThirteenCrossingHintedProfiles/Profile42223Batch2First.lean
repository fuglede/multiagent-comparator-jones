import Proofs.ThirteenCrossingHintedProfiles.Profile42223Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows42223_2_first_covered :
    (((rows42223_2.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints42223 r)).all finish42223) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
