import Proofs.FourteenCrossingProfiles.Five3272StemCheck0
import Proofs.FourteenCrossingProfiles.Five3272StemCheck3
import Proofs.FourteenCrossingProfiles.Five3272StemCheck6
import Proofs.FourteenCrossingProfiles.Five3272StemCheck9
import Proofs.FourteenCrossingProfiles.Five3272StemCheck12
import Proofs.FourteenCrossingProfiles.Five3272StemCheck15
import Proofs.FourteenCrossingProfiles.Five3272StemCheck18
import Proofs.FourteenCrossingProfiles.Five3272StemCheck21
import Proofs.FourteenCrossingProfiles.Five3272StemCheck24
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck0
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck2
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck4
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck6
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck8
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck10
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck12
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck14
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck16
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck18
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck20
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck22
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck24
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck25
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck26
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck28
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck30
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck32
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck34
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck36
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck38
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck40
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck42
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck44
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck46
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck48
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck50
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck52
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck54
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck56
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck58
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck60
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck62
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck64
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck66
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck68
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck70
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck72
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck74
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck76
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck78
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck80
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck82
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck84
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck86
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck88
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck90
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck92
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck94
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck96
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck98
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck100
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck102
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck104
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck106
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck108
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck110
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck112
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck114
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck116
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck118
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck120
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck122
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck124
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck126
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck128
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck130
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck132
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck134
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck136
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck138
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck140
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck142
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck144
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck146
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck148
import Proofs.FourteenCrossingProfiles.Five3272OrderCheck150

/-! Detection for the five-strand 3, 2, 7, 2 profile. -/

namespace Jones.FourteenCrossing.Five3272

open ThirteenCrossing

private def stemSizes : List Nat := [3,3,3,3,3,3,3,3,3]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [3,2,7,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [3,2,7,2] 3 :=
  fiveStemBatches_partition [3,2,7,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [3,2,7,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [3,2,7,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [3,2,7,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 7,
      (orders.drop 7).take 23,
      (orders.drop 30).take 11,
      (orders.drop 41).take 23,
      (orders.drop 64).take 27,
      (orders.drop 91).take 26,
      (orders.drop 117).take 34] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck3, stemCheck6, stemCheck9, stemCheck12, stemCheck15, stemCheck18,
      stemCheck21, stemCheck24⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [3,2,7,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact rejects25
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
  · exact rejects114
  · exact rejects116
  · exact rejects118
  · exact rejects120
  · exact rejects122
  · exact rejects124
  · exact rejects126
  · exact rejects128
  · exact rejects130
  · exact rejects132
  · exact rejects134
  · exact rejects136
  · exact rejects138
  · exact rejects140
  · exact rejects142
  · exact rejects144
  · exact rejects146
  · exact rejects148
  · exact rejects150

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [3,2,7,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five3272
