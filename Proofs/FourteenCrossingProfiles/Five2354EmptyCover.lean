import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch0
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch12
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch24
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch36
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch42
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch48
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch60
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch72
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch84
import Proofs.FourteenCrossingProfiles.Five2354EmptyChecks.Batch90

/-! Empty unsigned order cover for the five-strand 2, 3, 5, 4 profile. -/

namespace Jones.FourteenCrossing.Five2354

open ThirteenCrossing

private def batches : List (List (List Nat)) := [
  fiveStemBatch [2,3,5,4] 0 12,
  fiveStemBatch [2,3,5,4] 12 12,
  fiveStemBatch [2,3,5,4] 24 12,
  fiveStemBatch [2,3,5,4] 36 6,
  fiveStemBatch [2,3,5,4] 42 6,
  fiveStemBatch [2,3,5,4] 48 12,
  fiveStemBatch [2,3,5,4] 60 12,
  fiveStemBatch [2,3,5,4] 72 12,
  fiveStemBatch [2,3,5,4] 84 6,
  fiveStemBatch [2,3,5,4] 90 6
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem batches_eq : batches.flatten = maximalRunSeeds [2,3,5,4] 3 := by decide +kernel

theorem orders_eq_nil : ordersFor 4 [2,3,5,4] = [] := by
  apply no_orders_of_empty_stem_batches [2,3,5,4] batches batches_eq
  intro batch listed
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty0
  · exact empty12
  · exact empty24
  · exact empty36
  · exact empty42
  · exact empty48
  · exact empty60
  · exact empty72
  · exact empty84
  · exact empty90

end Jones.FourteenCrossing.Five2354
