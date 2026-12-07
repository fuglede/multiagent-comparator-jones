import Proofs.ThirteenCrossingHintedProfiles.Profile22342Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows22342_17_first_covered :
    (((rows22342_17.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints22342 r)).all finish22342) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
