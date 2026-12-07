import Proofs.FourteenCrossingProfiles.Five5324StemCheck0
import Proofs.FourteenCrossingProfiles.Five5324StemCheck6
import Proofs.FourteenCrossingProfiles.Five5324StemCheck12
import Proofs.FourteenCrossingProfiles.Five5324StemCheck18
import Proofs.FourteenCrossingProfiles.Five5324StemCheck24
import Proofs.FourteenCrossingProfiles.Five5324StemCheck30
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck0
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck5
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck10
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck15
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck20
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck25
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck30
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck35
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck40
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck45
import Proofs.FourteenCrossingProfiles.Five5324OrderCheck50

/-! Detection for the five-strand 5, 3, 2, 4 profile. -/

namespace Jones.FourteenCrossing.Five5324

open ThirteenCrossing

private def stemSizes : List Nat := [6,6,6,6,6,6]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [5,3,2,4] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [5,3,2,4] 3 :=
  fiveStemBatches_partition [5,3,2,4] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [5,3,2,4] = orders := by
  rw [ordersFor_eq_five_stem_batches [5,3,2,4] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [5,3,2,4]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 4,
      (orders.drop 4).take 0,
      (orders.drop 4).take 6,
      (orders.drop 10).take 24,
      (orders.drop 34).take 18] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck6, stemCheck12, stemCheck18, stemCheck24, stemCheck30⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [5,3,2,4]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects5
  · exact rejects10
  · exact rejects15
  · exact rejects20
  · exact rejects25
  · exact rejects30
  · exact rejects35
  · exact rejects40
  · exact rejects45
  · exact rejects50

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [5,3,2,4]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five5324
