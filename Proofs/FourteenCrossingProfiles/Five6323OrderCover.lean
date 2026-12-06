import Proofs.FourteenCrossingProfiles.Five6323StemCheck0
import Proofs.FourteenCrossingProfiles.Five6323StemCheck6
import Proofs.FourteenCrossingProfiles.Five6323StemCheck12
import Proofs.FourteenCrossingProfiles.Five6323StemCheck18
import Proofs.FourteenCrossingProfiles.Five6323StemCheck24
import Proofs.FourteenCrossingProfiles.Five6323StemCheck30
import Proofs.FourteenCrossingProfiles.Five6323StemCheck36
import Proofs.FourteenCrossingProfiles.Five6323StemCheck42
import Proofs.FourteenCrossingProfiles.Five6323StemCheck48
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck0
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck5
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck7
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck8
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck10
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck15
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck20
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck25
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck30
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck35
import Proofs.FourteenCrossingProfiles.Five6323OrderCheck40

/-! Detection for the five-strand 6, 3, 2, 3 profile. -/

namespace Jones.FourteenCrossing.Five6323

open ThirteenCrossing

private def stemSizes : List Nat := [6,6,6,6,6,6,6,6,6]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [6,3,2,3] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [6,3,2,3] 3 :=
  fiveStemBatches_partition [6,3,2,3] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [6,3,2,3] = orders := by
  rw [ordersFor_eq_five_stem_batches [6,3,2,3] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [6,3,2,3]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 5,
      (orders.drop 5).take 10,
      (orders.drop 15).take 10,
      (orders.drop 25).take 5,
      (orders.drop 30).take 5,
      (orders.drop 35).take 5,
      (orders.drop 40).take 5] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck6, stemCheck12, stemCheck18, stemCheck24, stemCheck30, stemCheck36,
      stemCheck42, stemCheck48⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [6,3,2,3]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects5
  · exact rejects7
  · exact rejects8
  · exact rejects10
  · exact rejects15
  · exact rejects20
  · exact rejects25
  · exact rejects30
  · exact rejects35
  · exact rejects40

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [6,3,2,3]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five6323
