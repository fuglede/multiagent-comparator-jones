import Proofs.FourteenCrossingProfiles.Five3335EmptyChecks.Batch0
import Proofs.FourteenCrossingProfiles.Five3335EmptyChecks.Batch14
import Proofs.FourteenCrossingProfiles.Five3335EmptyChecks.Batch21
import Proofs.FourteenCrossingProfiles.Five3335EmptyChecks.Batch28
import Proofs.FourteenCrossingProfiles.Five3335EmptyChecks.Batch35

/-! Empty unsigned order cover for the five-strand 3, 3, 3, 5 profile. -/

namespace Jones.FourteenCrossing.Five3335

open ThirteenCrossing

private def batches : List (List (List Nat)) := [
  fiveStemBatch [3,3,3,5] 0 14,
  fiveStemBatch [3,3,3,5] 14 7,
  fiveStemBatch [3,3,3,5] 21 7,
  fiveStemBatch [3,3,3,5] 28 7,
  fiveStemBatch [3,3,3,5] 35 7
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem batches_eq : batches.flatten = maximalRunSeeds [3,3,3,5] 3 := by decide +kernel

theorem orders_eq_nil : ordersFor 4 [3,3,3,5] = [] := by
  apply no_orders_of_empty_stem_batches [3,3,3,5] batches batches_eq
  intro batch listed
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact empty0
  · exact empty14
  · exact empty21
  · exact empty28
  · exact empty35

end Jones.FourteenCrossing.Five3335
