import Proofs.ThirteenCrossingHintedProfiles.Profile454Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile454Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows454_12_covered :
    ((rows454_12.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints454 r)).all finish454) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
