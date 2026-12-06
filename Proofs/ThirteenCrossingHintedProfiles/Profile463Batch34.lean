import Proofs.ThirteenCrossingHintedProfiles.Profile463Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile463Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows463_34_covered :
    ((rows463_34.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints463 r)).all finish463) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
