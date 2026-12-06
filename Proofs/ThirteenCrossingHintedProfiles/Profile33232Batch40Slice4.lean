import Proofs.ThirteenCrossingHintedProfiles.Profile33232Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33232_40_covered_slice4 :
    (signedPackedCandidates6WithSlotsSlice (rows33232_40.map Prod.fst).head! (hints33232 (rows33232_40.map Prod.fst).head!)
      64 4).all (check33232 (rows33232_40.map Prod.fst).head!) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
