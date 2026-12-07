import Proofs.FourteenCrossingProfiles.Five2444EmptyChecks.Batch0
import Proofs.FourteenCrossingProfiles.Five2444EmptyChecks.Batch31
import Proofs.FourteenCrossingProfiles.Five2444EmptyChecks.Batch62
import Proofs.FourteenCrossingProfiles.Five2444EmptyChecks.Batch93
import Proofs.FourteenCrossingProfiles.Five2444EmptyChecks.Batch124
import Proofs.FourteenCrossingProfiles.Five2444EmptyChecks.Batch155
import Proofs.FourteenCrossingProfiles.Five2444EmptyChecks.Batch170

/-! Empty unsigned order cover for the five-strand 2, 4, 4, 4 profile. -/

namespace Jones.FourteenCrossing.Five2444

open ThirteenCrossing

private def batches : List (List (List Nat)) := [
  fiveStemBatch [2,4,4,4] 0 31,
  fiveStemBatch [2,4,4,4] 31 31,
  fiveStemBatch [2,4,4,4] 62 31,
  fiveStemBatch [2,4,4,4] 93 31,
  fiveStemBatch [2,4,4,4] 124 31,
  fiveStemBatch [2,4,4,4] 155 15,
  fiveStemBatch [2,4,4,4] 170 16
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem batches_eq : batches.flatten = maximalRunSeeds [2,4,4,4] 3 := by decide +kernel

theorem orders_eq_nil : ordersFor 4 [2,4,4,4] = [] := by
  apply no_orders_of_empty_stem_batches [2,4,4,4] batches batches_eq
  intro batch listed
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty0
  · exact empty31
  · exact empty62
  · exact empty93
  · exact empty124
  · exact empty155
  · exact empty170

end Jones.FourteenCrossing.Five2444
