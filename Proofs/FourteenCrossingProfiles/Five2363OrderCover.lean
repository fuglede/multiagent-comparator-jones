import Proofs.FourteenCrossingProfiles.Five2363StemCheck0
import Proofs.FourteenCrossingProfiles.Five2363StemCheck4
import Proofs.FourteenCrossingProfiles.Five2363StemCheck8
import Proofs.FourteenCrossingProfiles.Five2363StemCheck12
import Proofs.FourteenCrossingProfiles.Five2363StemCheck16
import Proofs.FourteenCrossingProfiles.Five2363StemCheck20
import Proofs.FourteenCrossingProfiles.Five2363StemCheck24
import Proofs.FourteenCrossingProfiles.Five2363StemCheck28
import Proofs.FourteenCrossingProfiles.Five2363StemCheck32
import Proofs.FourteenCrossingProfiles.Five2363StemCheck36
import Proofs.FourteenCrossingProfiles.Five2363StemCheck40
import Proofs.FourteenCrossingProfiles.Five2363StemCheck44
import Proofs.FourteenCrossingProfiles.Five2363StemCheck48
import Proofs.FourteenCrossingProfiles.Five2363StemCheck52
import Proofs.FourteenCrossingProfiles.Five2363StemCheck56
import Proofs.FourteenCrossingProfiles.Five2363StemCheck60
import Proofs.FourteenCrossingProfiles.Five2363StemCheck64
import Proofs.FourteenCrossingProfiles.Five2363StemCheck68
import Proofs.FourteenCrossingProfiles.Five2363StemCheck72
import Proofs.FourteenCrossingProfiles.Five2363StemCheck76
import Proofs.FourteenCrossingProfiles.Five2363StemCheck80
import Proofs.FourteenCrossingProfiles.Five2363StemCheck84
import Proofs.FourteenCrossingProfiles.Five2363StemCheck88
import Proofs.FourteenCrossingProfiles.Five2363StemCheck92
import Proofs.FourteenCrossingProfiles.Five2363StemCheck96
import Proofs.FourteenCrossingProfiles.Five2363StemCheck100
import Proofs.FourteenCrossingProfiles.Five2363StemCheck104
import Proofs.FourteenCrossingProfiles.Five2363StemCheck108
import Proofs.FourteenCrossingProfiles.Five2363StemCheck112
import Proofs.FourteenCrossingProfiles.Five2363StemCheck116
import Proofs.FourteenCrossingProfiles.Five2363StemCheck118
import Proofs.FourteenCrossingProfiles.Five2363StemCheck120
import Proofs.FourteenCrossingProfiles.Five2363StemCheck124
import Proofs.FourteenCrossingProfiles.Five2363StemCheck128
import Proofs.FourteenCrossingProfiles.Five2363StemCheck132
import Proofs.FourteenCrossingProfiles.Five2363StemCheck136
import Proofs.FourteenCrossingProfiles.Five2363StemCheck140
import Proofs.FourteenCrossingProfiles.Five2363StemCheck144
import Proofs.FourteenCrossingProfiles.Five2363StemCheck148
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck0
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck2
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck4
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck6
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck8
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck10
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck12
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck14
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck16
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck18
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck20
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck21
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck22
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck23
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck24
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck26
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck28
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck29
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck30
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck32
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck34
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck35
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck36
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck38
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck40
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck41
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck42
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck43
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck44
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck46
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck48
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck50
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck52
import Proofs.FourteenCrossingProfiles.Five2363OrderCheck54

/-! Detection for the five-strand 2, 3, 6, 3 profile. -/

namespace Jones.FourteenCrossing.Five2363

open ThirteenCrossing

private def stemSizes : List Nat := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [2,3,6,3] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [2,3,6,3] 3 :=
  fiveStemBatches_partition [2,3,6,3] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [2,3,6,3] = orders := by
  rw [ordersFor_eq_five_stem_batches [2,3,6,3] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [2,3,6,3]) = [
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
      (orders.drop 0).take 2,
      (orders.drop 2).take 1,
      (orders.drop 3).take 1,
      (orders.drop 4).take 13,
      (orders.drop 17).take 0,
      (orders.drop 17).take 3,
      (orders.drop 20).take 1,
      (orders.drop 21).take 7,
      (orders.drop 28).take 3,
      (orders.drop 31).take 10,
      (orders.drop 41).take 5,
      (orders.drop 46).take 9] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck4, stemCheck8, stemCheck12, stemCheck16, stemCheck20, stemCheck24,
      stemCheck28, stemCheck32, stemCheck36, stemCheck40, stemCheck44, stemCheck48, stemCheck52,
      stemCheck56, stemCheck60, stemCheck64, stemCheck68, stemCheck72, stemCheck76, stemCheck80,
      stemCheck84, stemCheck88, stemCheck92, stemCheck96, stemCheck100, stemCheck104, stemCheck108,
      stemCheck112, stemCheck116, stemCheck118, stemCheck120, stemCheck124, stemCheck128, stemCheck132,
      stemCheck136, stemCheck140, stemCheck144, stemCheck148⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [2,3,6,3]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · exact rejects0
  · exact rejects2
  · exact rejects4
  · exact rejects6
  · exact rejects8
  · exact rejects10
  · exact rejects12
  · exact rejects14
  · exact rejects16
  · exact rejects18
  · exact rejects20
  · exact rejects21
  · exact rejects22
  · exact rejects23
  · exact rejects24
  · exact rejects26
  · exact rejects28
  · exact rejects29
  · exact rejects30
  · exact rejects32
  · exact rejects34
  · exact rejects35
  · exact rejects36
  · exact rejects38
  · exact rejects40
  · exact rejects41
  · exact rejects42
  · exact rejects43
  · exact rejects44
  · exact rejects46
  · exact rejects48
  · exact rejects50
  · exact rejects52
  · exact rejects54

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [2,3,6,3]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five2363
