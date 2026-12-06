import Proofs.ThirteenCrossingHintedProfiles.Profile32323Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32323_8_first_covered :
    (((rows32323_8.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32323 r)).all finish32323) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
