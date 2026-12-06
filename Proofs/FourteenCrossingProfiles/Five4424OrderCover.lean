import Proofs.FourteenCrossingProfiles.Five4424StemCheck0
import Proofs.FourteenCrossingProfiles.Five4424StemCheck12
import Proofs.FourteenCrossingProfiles.Five4424StemCheck24
import Proofs.FourteenCrossingProfiles.Five4424StemCheck36
import Proofs.FourteenCrossingProfiles.Five4424StemCheck48
import Proofs.FourteenCrossingProfiles.Five4424StemCheck60
import Proofs.FourteenCrossingProfiles.Five4424StemCheck72
import Proofs.FourteenCrossingProfiles.Five4424StemCheck84
import Proofs.FourteenCrossingProfiles.Five4424OrderCheck0
import Proofs.FourteenCrossingProfiles.Five4424OrderCheck6
import Proofs.FourteenCrossingProfiles.Five4424OrderCheck12
import Proofs.FourteenCrossingProfiles.Five4424OrderCheck18
import Proofs.FourteenCrossingProfiles.Five4424OrderCheck24
import Proofs.FourteenCrossingProfiles.Five4424OrderCheck30
import Proofs.FourteenCrossingProfiles.Five4424OrderCheck36

/-! Detection for the five-strand 4, 4, 2, 4 profile. -/

namespace Jones.FourteenCrossing.Five4424

open ThirteenCrossing

private def stemSizes : List Nat := [12,12,12,12,12,12,12,12]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [4,4,2,4] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [4,4,2,4] 3 :=
  fiveStemBatches_partition [4,4,2,4] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [4,4,2,4] = orders := by
  rw [ordersFor_eq_five_stem_batches [4,4,2,4] stemBatches stemPartition]
  simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,stemCheck0, stemCheck12, stemCheck24, stemCheck36, stemCheck48, stemCheck60, stemCheck72, stemCheck84]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [4,4,2,4]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects6
  · exact rejects12
  · exact rejects18
  · exact rejects24
  · exact rejects30
  · exact rejects36

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [4,4,2,4]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five4424
