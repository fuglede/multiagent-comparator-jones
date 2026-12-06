import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch0
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch3
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch6
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch8
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch10
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch13
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch14
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch16
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch18
import Proofs.FourteenCrossingProfiles.Five2264EmptyChecks.Batch19

/-! Empty unsigned order cover for the five-strand 2, 2, 6, 4 profile. -/

namespace Jones.FourteenCrossing.Five2264

open ThirteenCrossing

private def batches : List (List (List Nat)) := [
  fiveStemBatch [2,2,6,4] 0 3,
  fiveStemBatch [2,2,6,4] 3 3,
  fiveStemBatch [2,2,6,4] 6 2,
  fiveStemBatch [2,2,6,4] 8 2,
  fiveStemBatch [2,2,6,4] 10 3,
  fiveStemBatch [2,2,6,4] 13 1,
  fiveStemBatch [2,2,6,4] 14 2,
  fiveStemBatch [2,2,6,4] 16 2,
  fiveStemBatch [2,2,6,4] 18 1,
  fiveStemBatch [2,2,6,4] 19 1
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem batches_eq : batches.flatten = maximalRunSeeds [2,2,6,4] 3 := by decide +kernel

theorem orders_eq_nil : ordersFor 4 [2,2,6,4] = [] := by
  apply no_orders_of_empty_stem_batches [2,2,6,4] batches batches_eq
  intro batch listed
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty0
  · exact empty3
  · exact empty6
  · exact empty8
  · exact empty10
  · exact empty13
  · exact empty14
  · exact empty16
  · exact empty18
  · exact empty19

end Jones.FourteenCrossing.Five2264
