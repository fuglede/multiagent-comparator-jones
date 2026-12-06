import Proofs.ThirteenCrossingHintedProfiles.Profile33223Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33223_3_first_covered_before :
    (signedPackedCandidates6WithSlotsPart (rows33223_3.map Prod.fst)[0]! (hints33223 (rows33223_3.map Prod.fst)[0]!)
      128 false).all finish33223 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
