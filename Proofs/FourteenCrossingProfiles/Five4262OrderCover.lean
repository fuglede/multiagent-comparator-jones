import Proofs.FourteenCrossingProfiles.Five4262StemCheck0
import Proofs.FourteenCrossingProfiles.Five4262StemCheck4
import Proofs.FourteenCrossingProfiles.Five4262StemCheck8
import Proofs.FourteenCrossingProfiles.Five4262StemCheck12
import Proofs.FourteenCrossingProfiles.Five4262StemCheck16
import Proofs.FourteenCrossingProfiles.Five4262StemCheck20
import Proofs.FourteenCrossingProfiles.Five4262StemCheck24
import Proofs.FourteenCrossingProfiles.Five4262StemCheck28
import Proofs.FourteenCrossingProfiles.Five4262StemCheck32
import Proofs.FourteenCrossingProfiles.Five4262StemCheck36
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck0
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck2
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck4
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck6
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck8
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck10
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck12
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck14
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck16
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck18
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck20
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck22
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck24
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck26
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck28
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck30
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck32
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck34
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck36
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck38
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck40
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck42
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck44
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck46
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck48
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck50
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck52
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck54
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck56
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck58
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck60
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck62
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck64
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck66
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck68
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck70
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck72
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck74
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck76
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck78
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck80
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck82
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck84
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck86
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck88
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck90
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck92
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck94
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck96
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck98
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck100
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck102
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck104
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck106
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck108
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck110
import Proofs.FourteenCrossingProfiles.Five4262OrderCheck112

/-! Detection for the five-strand 4, 2, 6, 2 profile. -/

namespace Jones.FourteenCrossing.Five4262

open ThirteenCrossing

private def stemSizes : List Nat := [4,4,4,4,4,4,4,4,4,4]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [4,2,6,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [4,2,6,2] 3 :=
  fiveStemBatches_partition [4,2,6,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [4,2,6,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [4,2,6,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [4,2,6,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 7,
      (orders.drop 7).take 26,
      (orders.drop 33).take 36,
      (orders.drop 69).take 45] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck4, stemCheck8, stemCheck12, stemCheck16, stemCheck20, stemCheck24,
      stemCheck28, stemCheck32, stemCheck36⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [4,2,6,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact rejects22
  · exact rejects24
  · exact rejects26
  · exact rejects28
  · exact rejects30
  · exact rejects32
  · exact rejects34
  · exact rejects36
  · exact rejects38
  · exact rejects40
  · exact rejects42
  · exact rejects44
  · exact rejects46
  · exact rejects48
  · exact rejects50
  · exact rejects52
  · exact rejects54
  · exact rejects56
  · exact rejects58
  · exact rejects60
  · exact rejects62
  · exact rejects64
  · exact rejects66
  · exact rejects68
  · exact rejects70
  · exact rejects72
  · exact rejects74
  · exact rejects76
  · exact rejects78
  · exact rejects80
  · exact rejects82
  · exact rejects84
  · exact rejects86
  · exact rejects88
  · exact rejects90
  · exact rejects92
  · exact rejects94
  · exact rejects96
  · exact rejects98
  · exact rejects100
  · exact rejects102
  · exact rejects104
  · exact rejects106
  · exact rejects108
  · exact rejects110
  · exact rejects112

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [4,2,6,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five4262
