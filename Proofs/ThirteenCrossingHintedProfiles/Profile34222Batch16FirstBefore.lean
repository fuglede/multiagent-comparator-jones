import Proofs.ThirteenCrossingHintedProfiles.Profile34222Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows34222_16_first_covered_before :
    (signedPackedCandidates6WithSlotsPart (rows34222_16.map Prod.fst)[0]! (hints34222 (rows34222_16.map Prod.fst)[0]!)
      64 false).all finish34222 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
