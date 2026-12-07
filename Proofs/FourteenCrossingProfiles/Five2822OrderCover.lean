import Proofs.FourteenCrossingProfiles.Five2822StemCheck0
import Proofs.FourteenCrossingProfiles.Five2822StemCheck14
import Proofs.FourteenCrossingProfiles.Five2822StemCheck28
import Proofs.FourteenCrossingProfiles.Five2822StemCheck56
import Proofs.FourteenCrossingProfiles.Five2822StemCheck84
import Proofs.FourteenCrossingProfiles.Five2822StemCheck98
import Proofs.FourteenCrossingProfiles.Five2822StemCheck112
import Proofs.FourteenCrossingProfiles.Five2822StemCheck140
import Proofs.FourteenCrossingProfiles.Five2822StemCheck142
import Proofs.FourteenCrossingProfiles.Five2822StemCheck145
import Proofs.FourteenCrossingProfiles.Five2822StemCheck150
import Proofs.FourteenCrossingProfiles.Five2822StemCheck154
import Proofs.FourteenCrossingProfiles.Five2822StemCheck159
import Proofs.FourteenCrossingProfiles.Five2822StemCheck164
import Proofs.FourteenCrossingProfiles.Five2822StemCheck168
import Proofs.FourteenCrossingProfiles.Five2822StemCheck182
import Proofs.FourteenCrossingProfiles.Five2822StemCheck187
import Proofs.FourteenCrossingProfiles.Five2822StemCheck192
import Proofs.FourteenCrossingProfiles.Five2822StemCheck196
import Proofs.FourteenCrossingProfiles.Five2822StemCheck210
import Proofs.FourteenCrossingProfiles.Five2822StemCheck212
import Proofs.FourteenCrossingProfiles.Five2822StemCheck215
import Proofs.FourteenCrossingProfiles.Five2822StemCheck220
import Proofs.FourteenCrossingProfiles.Five2822StemCheck224
import Proofs.FourteenCrossingProfiles.Five2822StemCheck229
import Proofs.FourteenCrossingProfiles.Five2822StemCheck231
import Proofs.FourteenCrossingProfiles.Five2822StemCheck234
import Proofs.FourteenCrossingProfiles.Five2822StemCheck238
import Proofs.FourteenCrossingProfiles.Five2822StemCheck243
import Proofs.FourteenCrossingProfiles.Five2822StemCheck248
import Proofs.FourteenCrossingProfiles.Five2822OrderCheck0
import Proofs.FourteenCrossingProfiles.Five2822OrderCheck7
import Proofs.FourteenCrossingProfiles.Five2822OrderCheck14
import Proofs.FourteenCrossingProfiles.Five2822OrderCheck21

/-! Detection for the five-strand 2, 8, 2, 2 profile. -/

namespace Jones.FourteenCrossing.Five2822

open ThirteenCrossing

private def stemSizes : List Nat := [14, 14, 28, 28, 14, 14, 28, 2, 3, 5, 4, 5, 5, 4, 14, 5, 5, 4, 14, 2, 3, 5, 4, 5, 2, 3, 4, 5, 5, 4]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [2,8,2,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [2,8,2,2] 3 :=
  fiveStemBatches_partition [2,8,2,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [2,8,2,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [2,8,2,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [2,8,2,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 2,
      (orders.drop 2).take 4,
      (orders.drop 6).take 1,
      (orders.drop 7).take 8,
      (orders.drop 15).take 9,
      (orders.drop 24).take 4,
      (orders.drop 28).take 0] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck14, stemCheck28, stemCheck56, stemCheck84, stemCheck98, stemCheck112,
      stemCheck140, stemCheck142, stemCheck145, stemCheck150, stemCheck154, stemCheck159, stemCheck164,
      stemCheck168, stemCheck182, stemCheck187, stemCheck192, stemCheck196, stemCheck210, stemCheck212,
      stemCheck215, stemCheck220, stemCheck224, stemCheck229, stemCheck231, stemCheck234, stemCheck238,
      stemCheck243, stemCheck248⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [2,8,2,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects7
  · exact rejects14
  · exact rejects21

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [2,8,2,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five2822
