import Proofs.ThirteenCrossingHintedProfiles.Profile33232Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33232_54_covered_slice2 :
    (signedPackedCandidates6WithSlotsSlice (rows33232_54.map Prod.fst).head! (hints33232 (rows33232_54.map Prod.fst).head!)
      64 2).all (check33232 (rows33232_54.map Prod.fst).head!) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
