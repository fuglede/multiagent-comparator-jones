import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch51Slice0
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch51Slice1
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch51Slice2
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch51Slice3

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33232_51_covered :
    ((rows33232_51.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33232 r)).all (check33232 r)) = true := by
  let r := (rows33232_51.map Prod.fst).head!
  change ((signedPackedCandidates6WithSlots r (hints33232 r)).all (check33232 r) && true) = true
  rw [Bool.and_true]
  refine signedPackedCandidates6WithSlots_all_of_slices r (hints33232 r) 64 4
    (by decide) (by decide +kernel) (check33232 r) ?_
  have intervals : List.range 4 = [0, 1, 2, 3] := by decide
  simp only [intervals, List.all_cons, List.all_nil, r, rows33232_51_covered_slice0, rows33232_51_covered_slice1, rows33232_51_covered_slice2,
    rows33232_51_covered_slice3, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
