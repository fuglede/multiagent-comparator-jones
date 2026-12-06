import Proofs.ThirteenCrossingHintedProfiles.Profile553Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile553Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows553_45_middle_covered :
    ((((rows553_45.drop 2).take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints553 r)).all finish553) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
