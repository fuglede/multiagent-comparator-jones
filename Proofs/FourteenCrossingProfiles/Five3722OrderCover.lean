import Proofs.FourteenCrossingProfiles.Five3722StemCheck0
import Proofs.FourteenCrossingProfiles.Five3722StemCheck28
import Proofs.FourteenCrossingProfiles.Five3722StemCheck56
import Proofs.FourteenCrossingProfiles.Five3722StemCheck84
import Proofs.FourteenCrossingProfiles.Five3722StemCheck112
import Proofs.FourteenCrossingProfiles.Five3722StemCheck140
import Proofs.FourteenCrossingProfiles.Five3722StemCheck168
import Proofs.FourteenCrossingProfiles.Five3722StemCheck196
import Proofs.FourteenCrossingProfiles.Five3722StemCheck224
import Proofs.FourteenCrossingProfiles.Five3722StemCheck238
import Proofs.FourteenCrossingProfiles.Five3722StemCheck252
import Proofs.FourteenCrossingProfiles.Five3722StemCheck259
import Proofs.FourteenCrossingProfiles.Five3722StemCheck266
import Proofs.FourteenCrossingProfiles.Five3722StemCheck273
import Proofs.FourteenCrossingProfiles.Five3722StemCheck280
import Proofs.FourteenCrossingProfiles.Five3722StemCheck308
import Proofs.FourteenCrossingProfiles.Five3722StemCheck336
import Proofs.FourteenCrossingProfiles.Five3722StemCheck364
import Proofs.FourteenCrossingProfiles.Five3722StemCheck392
import Proofs.FourteenCrossingProfiles.Five3722StemCheck420
import Proofs.FourteenCrossingProfiles.Five3722StemCheck434
import Proofs.FourteenCrossingProfiles.Five3722StemCheck441
import Proofs.FourteenCrossingProfiles.Five3722StemCheck448
import Proofs.FourteenCrossingProfiles.Five3722StemCheck455
import Proofs.FourteenCrossingProfiles.Five3722StemCheck462
import Proofs.FourteenCrossingProfiles.Five3722StemCheck476
import Proofs.FourteenCrossingProfiles.Five3722StemCheck504
import Proofs.FourteenCrossingProfiles.Five3722StemCheck518
import Proofs.FourteenCrossingProfiles.Five3722StemCheck532
import Proofs.FourteenCrossingProfiles.Five3722StemCheck546
import Proofs.FourteenCrossingProfiles.Five3722StemCheck553
import Proofs.FourteenCrossingProfiles.Five3722StemCheck560
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck0
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck8
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck16
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck24
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck32
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck36
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck40
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck48
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck52
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck56
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck60
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck64
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck68
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck72
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck80
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck84
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck88
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck96
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck100
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck104
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck108
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck112
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck120
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck128
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck132
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck136
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck140
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck144
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck152
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck160
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck164
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck168
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck172
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck176
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck180
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck184
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck188
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck192
import Proofs.FourteenCrossingProfiles.Five3722OrderCheck200

/-! Detection for the five-strand 3, 7, 2, 2 profile. -/

namespace Jones.FourteenCrossing.Five3722

open ThirteenCrossing

private def stemSizes : List Nat := [28, 28, 28, 28, 28, 28, 28, 28, 14, 14, 7, 7, 7, 7, 28, 28, 28, 28, 28, 14, 7, 7, 7, 7, 14, 28, 14, 14, 14, 7, 7, 28]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [3,7,2,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [3,7,2,2] 3 :=
  fiveStemBatches_partition [3,7,2,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [3,7,2,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [3,7,2,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [3,7,2,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 12,
      (orders.drop 12).take 0,
      (orders.drop 12).take 0,
      (orders.drop 12).take 0,
      (orders.drop 12).take 0,
      (orders.drop 12).take 0,
      (orders.drop 12).take 10,
      (orders.drop 22).take 8,
      (orders.drop 30).take 0,
      (orders.drop 30).take 21,
      (orders.drop 51).take 0,
      (orders.drop 51).take 0,
      (orders.drop 51).take 3,
      (orders.drop 54).take 23,
      (orders.drop 77).take 0,
      (orders.drop 77).take 0,
      (orders.drop 77).take 6,
      (orders.drop 83).take 10,
      (orders.drop 93).take 8,
      (orders.drop 101).take 8,
      (orders.drop 109).take 20,
      (orders.drop 129).take 0,
      (orders.drop 129).take 17,
      (orders.drop 146).take 22,
      (orders.drop 168).take 10,
      (orders.drop 178).take 12,
      (orders.drop 190).take 14] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck28, stemCheck56, stemCheck84, stemCheck112, stemCheck140, stemCheck168,
      stemCheck196, stemCheck224, stemCheck238, stemCheck252, stemCheck259, stemCheck266, stemCheck273,
      stemCheck280, stemCheck308, stemCheck336, stemCheck364, stemCheck392, stemCheck420, stemCheck434,
      stemCheck441, stemCheck448, stemCheck455, stemCheck462, stemCheck476, stemCheck504, stemCheck518,
      stemCheck532, stemCheck546, stemCheck553, stemCheck560⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [3,7,2,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects8
  · exact rejects16
  · exact rejects24
  · exact rejects32
  · exact rejects36
  · exact rejects40
  · exact rejects48
  · exact rejects52
  · exact rejects56
  · exact rejects60
  · exact rejects64
  · exact rejects68
  · exact rejects72
  · exact rejects80
  · exact rejects84
  · exact rejects88
  · exact rejects96
  · exact rejects100
  · exact rejects104
  · exact rejects108
  · exact rejects112
  · exact rejects120
  · exact rejects128
  · exact rejects132
  · exact rejects136
  · exact rejects140
  · exact rejects144
  · exact rejects152
  · exact rejects160
  · exact rejects164
  · exact rejects168
  · exact rejects172
  · exact rejects176
  · exact rejects180
  · exact rejects184
  · exact rejects188
  · exact rejects192
  · exact rejects200

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [3,7,2,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five3722
