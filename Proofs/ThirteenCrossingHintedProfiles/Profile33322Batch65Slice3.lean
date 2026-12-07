import Proofs.ThirteenCrossingHintedProfiles.Profile33322Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile33322Pending

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33322_65_covered_slice3 :
    (signedPackedCandidates6WithSlotsSlice (rows33322_65.map Prod.fst).head! (hints33322 (rows33322_65.map Prod.fst).head!)
      64 3).all (check33322 (rows33322_65.map Prod.fst).head!) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
