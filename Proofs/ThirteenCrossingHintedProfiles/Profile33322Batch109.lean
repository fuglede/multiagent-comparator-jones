import Proofs.ThirteenCrossingHintedProfiles.Profile33322Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile33322Pending

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33322_109_covered :
    ((rows33322_109.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33322 r)).all (check33322 r)) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
