import Proofs.FourteenCrossingProfiles.Five6233StemCheck0
import Proofs.FourteenCrossingProfiles.Five6233StemCheck3
import Proofs.FourteenCrossingProfiles.Five6233StemCheck6
import Proofs.FourteenCrossingProfiles.Five6233StemCheck9
import Proofs.FourteenCrossingProfiles.Five6233StemCheck12
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck0
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck3
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck6
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck9
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck12
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck18
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck21
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck24
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck30
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck33
import Proofs.FourteenCrossingProfiles.Five6233OrderCheck36

/-! Detection for the five-strand 6, 2, 3, 3 profile. -/

namespace Jones.FourteenCrossing.Five6233

open ThirteenCrossing

private def stemSizes : List Nat := [3,3,3,3,3]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [6,2,3,3] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [6,2,3,3] 3 :=
  fiveStemBatches_partition [6,2,3,3] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [6,2,3,3] = orders := by
  rw [ordersFor_eq_five_stem_batches [6,2,3,3] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [6,2,3,3]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 12,
      (orders.drop 12).take 0,
      (orders.drop 12).take 0,
      (orders.drop 12).take 29] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck3, stemCheck6, stemCheck9, stemCheck12⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [6,2,3,3]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects3
  · exact rejects6
  · exact rejects9
  · exact rejects12
  · exact rejects18
  · exact rejects21
  · exact rejects24
  · exact rejects30
  · exact rejects33
  · exact rejects36

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [6,2,3,3]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five6233
