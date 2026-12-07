import Proofs.FourteenCrossingProfiles.Five4235StemCheck0
import Proofs.FourteenCrossingProfiles.Five4235StemCheck2
import Proofs.FourteenCrossingProfiles.Five4235StemCheck4
import Proofs.FourteenCrossingProfiles.Five4235StemCheck6
import Proofs.FourteenCrossingProfiles.Five4235StemCheck8
import Proofs.FourteenCrossingProfiles.Five4235OrderCheck0
import Proofs.FourteenCrossingProfiles.Five4235OrderCheck6
import Proofs.FourteenCrossingProfiles.Five4235OrderCheck12
import Proofs.FourteenCrossingProfiles.Five4235OrderCheck18
import Proofs.FourteenCrossingProfiles.Five4235OrderCheck24
import Proofs.FourteenCrossingProfiles.Five4235OrderCheck30

/-! Detection for the five-strand 4, 2, 3, 5 profile. -/

namespace Jones.FourteenCrossing.Five4235

open ThirteenCrossing

private def stemBatches : List (List (List Nat)) := [
  fiveStemBatch [4,2,3,5] 0 2,
  fiveStemBatch [4,2,3,5] 2 2,
  fiveStemBatch [4,2,3,5] 4 2,
  fiveStemBatch [4,2,3,5] 6 2,
  fiveStemBatch [4,2,3,5] 8 2
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [4,2,3,5] 3 := by decide +kernel

private theorem orders_eq : ordersFor 4 [4,2,3,5] = orders := by
  rw [ordersFor_eq_five_stem_batches [4,2,3,5] stemBatches stemPartition]
  simp only [stemBatches,List.flatMap_cons,List.flatMap_nil,stemCheck0, stemCheck2, stemCheck4, stemCheck6, stemCheck8]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [4,2,3,5]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects6
  · exact rejects12
  · exact rejects18
  · exact rejects24
  · exact rejects30

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [4,2,3,5]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five4235
