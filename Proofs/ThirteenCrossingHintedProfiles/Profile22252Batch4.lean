import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows22252_4_covered :
    ((rows22252_4.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (profileLoweringHints 5 r)).all finish22252) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
