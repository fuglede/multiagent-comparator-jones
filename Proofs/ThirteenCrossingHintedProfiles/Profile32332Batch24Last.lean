import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24LastSlice0
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24LastSlice1
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24LastSlice2
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24LastSlice3
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24LastSlice4
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24LastSlice5
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24LastSlice6
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24LastSlice7

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32332_24_last_covered :
    (((rows32332_24.drop 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332) = true := by
  let r := (rows32332_24.map Prod.fst)[1]!
  change ((signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332 && true) = true
  rw [Bool.and_true]
  refine signedPackedCandidates6WithSlots_all_of_slices r (hints32332 r) 64 8
    (by decide) (by decide +kernel) finish32332 ?_
  have intervals : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [intervals, List.all_cons, List.all_nil, r, rows32332_24_last_covered_slice0, rows32332_24_last_covered_slice1, rows32332_24_last_covered_slice2,
    rows32332_24_last_covered_slice3, rows32332_24_last_covered_slice4, rows32332_24_last_covered_slice5,
    rows32332_24_last_covered_slice6, rows32332_24_last_covered_slice7, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
