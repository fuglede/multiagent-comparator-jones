import Proofs.FourteenCrossingProfiles.Five6422StemCheck0
import Proofs.FourteenCrossingProfiles.Five6422StemCheck22
import Proofs.FourteenCrossingProfiles.Five6422StemCheck44
import Proofs.FourteenCrossingProfiles.Five6422StemCheck66
import Proofs.FourteenCrossingProfiles.Five6422StemCheck77
import Proofs.FourteenCrossingProfiles.Five6422StemCheck88
import Proofs.FourteenCrossingProfiles.Five6422StemCheck99
import Proofs.FourteenCrossingProfiles.Five6422StemCheck110
import Proofs.FourteenCrossingProfiles.Five6422StemCheck121
import Proofs.FourteenCrossingProfiles.Five6422StemCheck132
import Proofs.FourteenCrossingProfiles.Five6422StemCheck143
import Proofs.FourteenCrossingProfiles.Five6422StemCheck154
import Proofs.FourteenCrossingProfiles.Five6422StemCheck165
import Proofs.FourteenCrossingProfiles.Five6422StemCheck176
import Proofs.FourteenCrossingProfiles.Five6422StemCheck181
import Proofs.FourteenCrossingProfiles.Five6422StemCheck187
import Proofs.FourteenCrossingProfiles.Five6422StemCheck198
import Proofs.FourteenCrossingProfiles.Five6422StemCheck203
import Proofs.FourteenCrossingProfiles.Five6422StemCheck209
import Proofs.FourteenCrossingProfiles.Five6422StemCheck220
import Proofs.FourteenCrossingProfiles.Five6422StemCheck231
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck0
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck3
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck6
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck12
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck13
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck14
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck15
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck18
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck21
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck24
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck30
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck36
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck39
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck40
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck42
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck48
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck54
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck55
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck57
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck60
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck63
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck66
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck72
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck78
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck84
import Proofs.FourteenCrossingProfiles.Five6422OrderCheck90

/-! Detection for the five-strand 6, 4, 2, 2 profile. -/

namespace Jones.FourteenCrossing.Five6422

open ThirteenCrossing

private def stemSizes : List Nat := [22, 22, 22, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 5, 6, 11, 5, 6, 11, 11, 11]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [6,4,2,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [6,4,2,2] 3 :=
  fiveStemBatches_partition [6,4,2,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [6,4,2,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [6,4,2,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [6,4,2,2]) = [
      (orders.drop 0).take 1,
      (orders.drop 1).take 1,
      (orders.drop 2).take 6,
      (orders.drop 8).take 0,
      (orders.drop 8).take 8,
      (orders.drop 16).take 13,
      (orders.drop 29).take 6,
      (orders.drop 35).take 12,
      (orders.drop 47).take 0,
      (orders.drop 47).take 6,
      (orders.drop 53).take 0,
      (orders.drop 53).take 12,
      (orders.drop 65).take 0,
      (orders.drop 65).take 0,
      (orders.drop 65).take 8,
      (orders.drop 73).take 4,
      (orders.drop 77).take 0,
      (orders.drop 77).take 6,
      (orders.drop 83).take 2,
      (orders.drop 85).take 10,
      (orders.drop 95).take 0] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck22, stemCheck44, stemCheck66, stemCheck77, stemCheck88, stemCheck99,
      stemCheck110, stemCheck121, stemCheck132, stemCheck143, stemCheck154, stemCheck165, stemCheck176,
      stemCheck181, stemCheck187, stemCheck198, stemCheck203, stemCheck209, stemCheck220, stemCheck231⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [6,4,2,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects3
  · exact rejects6
  · exact rejects12
  · exact rejects13
  · exact rejects14
  · exact rejects15
  · exact rejects18
  · exact rejects21
  · exact rejects24
  · exact rejects30
  · exact rejects36
  · exact rejects39
  · exact rejects40
  · exact rejects42
  · exact rejects48
  · exact rejects54
  · exact rejects55
  · exact rejects57
  · exact rejects60
  · exact rejects63
  · exact rejects66
  · exact rejects72
  · exact rejects78
  · exact rejects84
  · exact rejects90

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [6,4,2,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five6422
