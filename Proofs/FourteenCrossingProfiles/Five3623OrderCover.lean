import Proofs.FourteenCrossingProfiles.Five3623StemCheck0
import Proofs.FourteenCrossingProfiles.Five3623StemCheck18
import Proofs.FourteenCrossingProfiles.Five3623StemCheck36
import Proofs.FourteenCrossingProfiles.Five3623StemCheck54
import Proofs.FourteenCrossingProfiles.Five3623StemCheck72
import Proofs.FourteenCrossingProfiles.Five3623StemCheck81
import Proofs.FourteenCrossingProfiles.Five3623StemCheck90
import Proofs.FourteenCrossingProfiles.Five3623StemCheck99
import Proofs.FourteenCrossingProfiles.Five3623StemCheck108
import Proofs.FourteenCrossingProfiles.Five3623StemCheck126
import Proofs.FourteenCrossingProfiles.Five3623StemCheck144
import Proofs.FourteenCrossingProfiles.Five3623StemCheck162
import Proofs.FourteenCrossingProfiles.Five3623StemCheck171
import Proofs.FourteenCrossingProfiles.Five3623StemCheck180
import Proofs.FourteenCrossingProfiles.Five3623StemCheck198
import Proofs.FourteenCrossingProfiles.Five3623StemCheck216
import Proofs.FourteenCrossingProfiles.Five3623StemCheck225
import Proofs.FourteenCrossingProfiles.Five3623StemCheck234
import Proofs.FourteenCrossingProfiles.Five3623StemCheck243
import Proofs.FourteenCrossingProfiles.Five3623StemCheck252
import Proofs.FourteenCrossingProfiles.Five3623StemCheck261
import Proofs.FourteenCrossingProfiles.Five3623StemCheck270
import Proofs.FourteenCrossingProfiles.Five3623StemCheck279
import Proofs.FourteenCrossingProfiles.Five3623StemCheck288
import Proofs.FourteenCrossingProfiles.Five3623StemCheck297
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck0
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck5
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck10
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck12
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck15
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck20
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck25
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck30
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck32
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck35
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck40
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck45
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck50
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck55
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck60
import Proofs.FourteenCrossingProfiles.Five3623OrderCheck65

/-! Detection for the five-strand 3, 6, 2, 3 profile. -/

namespace Jones.FourteenCrossing.Five3623

open ThirteenCrossing

private def stemSizes : List Nat := [18, 18, 18, 18, 9, 9, 9, 9, 18, 18, 18, 9, 9, 18, 18, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [3,6,2,3] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [3,6,2,3] 3 :=
  fiveStemBatches_partition [3,6,2,3] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [3,6,2,3] = orders := by
  rw [ordersFor_eq_five_stem_batches [3,6,2,3] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [3,6,2,3]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 2,
      (orders.drop 2).take 1,
      (orders.drop 3).take 0,
      (orders.drop 3).take 0,
      (orders.drop 3).take 0,
      (orders.drop 3).take 0,
      (orders.drop 3).take 7,
      (orders.drop 10).take 0,
      (orders.drop 10).take 0,
      (orders.drop 10).take 0,
      (orders.drop 10).take 4,
      (orders.drop 14).take 5,
      (orders.drop 19).take 0,
      (orders.drop 19).take 0,
      (orders.drop 19).take 4,
      (orders.drop 23).take 6,
      (orders.drop 29).take 12,
      (orders.drop 41).take 19,
      (orders.drop 60).take 10] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck18, stemCheck36, stemCheck54, stemCheck72, stemCheck81, stemCheck90,
      stemCheck99, stemCheck108, stemCheck126, stemCheck144, stemCheck162, stemCheck171, stemCheck180,
      stemCheck198, stemCheck216, stemCheck225, stemCheck234, stemCheck243, stemCheck252, stemCheck261,
      stemCheck270, stemCheck279, stemCheck288, stemCheck297⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [3,6,2,3]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects5
  · exact rejects10
  · exact rejects12
  · exact rejects15
  · exact rejects20
  · exact rejects25
  · exact rejects30
  · exact rejects32
  · exact rejects35
  · exact rejects40
  · exact rejects45
  · exact rejects50
  · exact rejects55
  · exact rejects60
  · exact rejects65

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [3,6,2,3]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five3623
