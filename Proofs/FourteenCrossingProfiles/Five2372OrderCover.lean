import Proofs.FourteenCrossingProfiles.Five2372StemCheck0
import Proofs.FourteenCrossingProfiles.Five2372StemCheck15
import Proofs.FourteenCrossingProfiles.Five2372StemCheck22
import Proofs.FourteenCrossingProfiles.Five2372StemCheck26
import Proofs.FourteenCrossingProfiles.Five2372StemCheck30
import Proofs.FourteenCrossingProfiles.Five2372StemCheck37
import Proofs.FourteenCrossingProfiles.Five2372StemCheck45
import Proofs.FourteenCrossingProfiles.Five2372StemCheck52
import Proofs.FourteenCrossingProfiles.Five2372StemCheck56
import Proofs.FourteenCrossingProfiles.Five2372StemCheck60
import Proofs.FourteenCrossingProfiles.Five2372StemCheck67
import Proofs.FourteenCrossingProfiles.Five2372StemCheck75
import Proofs.FourteenCrossingProfiles.Five2372StemCheck78
import Proofs.FourteenCrossingProfiles.Five2372StemCheck82
import Proofs.FourteenCrossingProfiles.Five2372StemCheck86
import Proofs.FourteenCrossingProfiles.Five2372StemCheck90
import Proofs.FourteenCrossingProfiles.Five2372StemCheck97
import Proofs.FourteenCrossingProfiles.Five2372StemCheck105
import Proofs.FourteenCrossingProfiles.Five2372StemCheck120
import Proofs.FourteenCrossingProfiles.Five2372StemCheck123
import Proofs.FourteenCrossingProfiles.Five2372StemCheck127
import Proofs.FourteenCrossingProfiles.Five2372StemCheck131
import Proofs.FourteenCrossingProfiles.Five2372StemCheck135
import Proofs.FourteenCrossingProfiles.Five2372StemCheck138
import Proofs.FourteenCrossingProfiles.Five2372StemCheck142
import Proofs.FourteenCrossingProfiles.Five2372StemCheck146
import Proofs.FourteenCrossingProfiles.Five2372StemCheck150
import Proofs.FourteenCrossingProfiles.Five2372StemCheck153
import Proofs.FourteenCrossingProfiles.Five2372StemCheck157
import Proofs.FourteenCrossingProfiles.Five2372StemCheck161
import Proofs.FourteenCrossingProfiles.Five2372StemCheck165
import Proofs.FourteenCrossingProfiles.Five2372StemCheck168
import Proofs.FourteenCrossingProfiles.Five2372StemCheck172
import Proofs.FourteenCrossingProfiles.Five2372StemCheck176
import Proofs.FourteenCrossingProfiles.Five2372StemCheck180
import Proofs.FourteenCrossingProfiles.Five2372StemCheck187
import Proofs.FourteenCrossingProfiles.Five2372StemCheck195
import Proofs.FourteenCrossingProfiles.Five2372StemCheck202
import Proofs.FourteenCrossingProfiles.Five2372StemCheck206
import Proofs.FourteenCrossingProfiles.Five2372StemCheck210
import Proofs.FourteenCrossingProfiles.Five2372StemCheck217
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck0
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck4
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck8
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck12
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck16
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck20
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck24
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck28
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck32
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck34
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck36
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck40
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck44
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck48
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck52
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck56
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck60
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck64
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck68
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck72
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck76
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck80
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck84
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck88
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck92
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck96
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck100
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck104
import Proofs.FourteenCrossingProfiles.Five2372OrderCheck108

/-! Detection for the five-strand 2, 3, 7, 2 profile. -/

namespace Jones.FourteenCrossing.Five2372

open ThirteenCrossing

private def stemSizes : List Nat := [15, 7, 4, 4, 7, 8, 7, 4, 4, 7, 8, 3, 4, 4, 4, 7, 8, 15, 3, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 7, 8, 7, 4, 4, 7, 8]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [2,3,7,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [2,3,7,2] 3 :=
  fiveStemBatches_partition [2,3,7,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [2,3,7,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [2,3,7,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [2,3,7,2]) = [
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
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 3,
      (orders.drop 3).take 1,
      (orders.drop 4).take 4,
      (orders.drop 8).take 2,
      (orders.drop 10).take 15,
      (orders.drop 25).take 0,
      (orders.drop 25).take 4,
      (orders.drop 29).take 6,
      (orders.drop 35).take 12,
      (orders.drop 47).take 8,
      (orders.drop 55).take 16,
      (orders.drop 71).take 5,
      (orders.drop 76).take 19,
      (orders.drop 95).take 15] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck15, stemCheck22, stemCheck26, stemCheck30, stemCheck37, stemCheck45,
      stemCheck52, stemCheck56, stemCheck60, stemCheck67, stemCheck75, stemCheck78, stemCheck82,
      stemCheck86, stemCheck90, stemCheck97, stemCheck105, stemCheck120, stemCheck123, stemCheck127,
      stemCheck131, stemCheck135, stemCheck138, stemCheck142, stemCheck146, stemCheck150, stemCheck153,
      stemCheck157, stemCheck161, stemCheck165, stemCheck168, stemCheck172, stemCheck176, stemCheck180,
      stemCheck187, stemCheck195, stemCheck202, stemCheck206, stemCheck210, stemCheck217⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [2,3,7,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects4
  · exact rejects8
  · exact rejects12
  · exact rejects16
  · exact rejects20
  · exact rejects24
  · exact rejects28
  · exact rejects32
  · exact rejects34
  · exact rejects36
  · exact rejects40
  · exact rejects44
  · exact rejects48
  · exact rejects52
  · exact rejects56
  · exact rejects60
  · exact rejects64
  · exact rejects68
  · exact rejects72
  · exact rejects76
  · exact rejects80
  · exact rejects84
  · exact rejects88
  · exact rejects92
  · exact rejects96
  · exact rejects100
  · exact rejects104
  · exact rejects108

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [2,3,7,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five2372
