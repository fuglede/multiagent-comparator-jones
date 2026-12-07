import Proofs.ThirteenCrossingHintedProfiles.Profile33322Batch105Slice0
import Proofs.ThirteenCrossingHintedProfiles.Profile33322Batch105Slice1

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows33322_105_covered :
    ((rows33322_105.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33322 r)).all (check33322 r)) = true := by
  let r := (rows33322_105.map Prod.fst).head!
  change ((signedPackedCandidates6WithSlots r (hints33322 r)).all (check33322 r) && true) = true
  rw [Bool.and_true]
  refine signedPackedCandidates6WithSlots_all_of_slices r (hints33322 r) 64 2
    (by decide) (by decide +kernel) (check33322 r) ?_
  have intervals : List.range 2 = [0, 1] := by decide
  simp only [intervals, List.all_cons, List.all_nil, r, rows33322_105_covered_slice0, rows33322_105_covered_slice1, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
