import Proofs.FourteenCrossingProfiles.Five2255EmptyChecks.Batch0
import Proofs.FourteenCrossingProfiles.Five2255EmptyChecks.Batch4
import Proofs.FourteenCrossingProfiles.Five2255EmptyChecks.Batch7
import Proofs.FourteenCrossingProfiles.Five2255EmptyChecks.Batch10

/-! Empty unsigned order cover for the five-strand 2, 2, 5, 5 profile. -/

namespace Jones.FourteenCrossing.Five2255

open ThirteenCrossing

private def batches : List (List (List Nat)) := [
  fiveStemBatch [2,2,5,5] 0 4,
  fiveStemBatch [2,2,5,5] 4 3,
  fiveStemBatch [2,2,5,5] 7 3,
  fiveStemBatch [2,2,5,5] 10 4
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem batches_eq : batches.flatten = maximalRunSeeds [2,2,5,5] 3 := by decide +kernel

theorem orders_eq_nil : ordersFor 4 [2,2,5,5] = [] := by
  apply no_orders_of_empty_stem_batches [2,2,5,5] batches batches_eq
  intro batch listed
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact empty0
  · exact empty4
  · exact empty7
  · exact empty10

end Jones.FourteenCrossing.Five2255
