import Proofs.ThirteenCrossingHintedProfiles.Profile364Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile364Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows364_16_covered :
    ((rows364_16.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints364 r)).all finish364) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
