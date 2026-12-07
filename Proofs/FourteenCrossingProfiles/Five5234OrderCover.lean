import Proofs.FourteenCrossingProfiles.Five5234StemCheck0
import Proofs.FourteenCrossingProfiles.Five5234StemCheck3
import Proofs.FourteenCrossingProfiles.Five5234StemCheck4
import Proofs.FourteenCrossingProfiles.Five5234StemCheck5
import Proofs.FourteenCrossingProfiles.Five5234StemCheck8
import Proofs.FourteenCrossingProfiles.Five5234StemCheck9
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck0
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck5
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck7
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck10
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck12
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck15
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck20
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck22
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck25
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck30
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck35
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck37
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck40
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck45
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck50
import Proofs.FourteenCrossingProfiles.Five5234OrderCheck55

/-! Detection for the five-strand 5, 2, 3, 4 profile. -/

namespace Jones.FourteenCrossing.Five5234

open ThirteenCrossing

private def stemSizes : List Nat := [3, 1, 1, 3, 1, 1]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [5,2,3,4] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [5,2,3,4] 3 :=
  fiveStemBatches_partition [5,2,3,4] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [5,2,3,4] = orders := by
  rw [ordersFor_eq_five_stem_batches [5,2,3,4] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [5,2,3,4]) = [
      (orders.drop 0).take 2,
      (orders.drop 2).take 13,
      (orders.drop 15).take 13,
      (orders.drop 28).take 6,
      (orders.drop 34).take 13,
      (orders.drop 47).take 13] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck3, stemCheck4, stemCheck5, stemCheck8, stemCheck9⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [5,2,3,4]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact rejects0
  · exact rejects5
  · exact rejects7
  · exact rejects10
  · exact rejects12
  · exact rejects15
  · exact rejects20
  · exact rejects22
  · exact rejects25
  · exact rejects30
  · exact rejects35
  · exact rejects37
  · exact rejects40
  · exact rejects45
  · exact rejects50
  · exact rejects55

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [5,2,3,4]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five5234
