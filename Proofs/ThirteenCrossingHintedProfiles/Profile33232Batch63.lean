import Proofs.ThirteenCrossingHintedProfiles.Profile33232Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33232_63_covered :
    ((rows33232_63.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33232 r)).all (check33232 r)) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
