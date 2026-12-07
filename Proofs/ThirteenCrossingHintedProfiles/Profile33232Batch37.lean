import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37Slice0
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37Slice1
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37Slice2
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37Slice3
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37Slice4
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37Slice5
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37Slice6
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37Slice7

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33232_37_covered :
    ((rows33232_37.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33232 r)).all (check33232 r)) = true := by
  let r := (rows33232_37.map Prod.fst).head!
  change ((signedPackedCandidates6WithSlots r (hints33232 r)).all (check33232 r) && true) = true
  rw [Bool.and_true]
  refine signedPackedCandidates6WithSlots_all_of_slices r (hints33232 r) 64 8
    (by decide) (by decide +kernel) (check33232 r) ?_
  have intervals : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [intervals, List.all_cons, List.all_nil, r, rows33232_37_covered_slice0, rows33232_37_covered_slice1, rows33232_37_covered_slice2,
    rows33232_37_covered_slice3, rows33232_37_covered_slice4, rows33232_37_covered_slice5,
    rows33232_37_covered_slice6, rows33232_37_covered_slice7, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
