import Proofs.FourteenCrossingProfiles.Five4523StemCheck0
import Proofs.FourteenCrossingProfiles.Five4523StemCheck12
import Proofs.FourteenCrossingProfiles.Five4523StemCheck24
import Proofs.FourteenCrossingProfiles.Five4523StemCheck36
import Proofs.FourteenCrossingProfiles.Five4523StemCheck48
import Proofs.FourteenCrossingProfiles.Five4523StemCheck60
import Proofs.FourteenCrossingProfiles.Five4523StemCheck72
import Proofs.FourteenCrossingProfiles.Five4523StemCheck84
import Proofs.FourteenCrossingProfiles.Five4523StemCheck96
import Proofs.FourteenCrossingProfiles.Five4523StemCheck108
import Proofs.FourteenCrossingProfiles.Five4523StemCheck120
import Proofs.FourteenCrossingProfiles.Five4523StemCheck132
import Proofs.FourteenCrossingProfiles.Five4523StemCheck144
import Proofs.FourteenCrossingProfiles.Five4523StemCheck150
import Proofs.FourteenCrossingProfiles.Five4523StemCheck156
import Proofs.FourteenCrossingProfiles.Five4523StemCheck168
import Proofs.FourteenCrossingProfiles.Five4523StemCheck180
import Proofs.FourteenCrossingProfiles.Five4523StemCheck192
import Proofs.FourteenCrossingProfiles.Five4523StemCheck204
import Proofs.FourteenCrossingProfiles.Five4523StemCheck216
import Proofs.FourteenCrossingProfiles.Five4523StemCheck228
import Proofs.FourteenCrossingProfiles.Five4523StemCheck240
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck0
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck3
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck6
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck9
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck12
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck15
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck18
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck21
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck24
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck27
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck30
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck33
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck36
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck39
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck42
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck45
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck48
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck51
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck54
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck57
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck60
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck63
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck66
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck69
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck72
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck75
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck78
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck81
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck84
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck87
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck90
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck93
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck96
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck99
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck102
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck105
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck108
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck111
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck114
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck117
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck120
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck123
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck126
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck129
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck132
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck135
import Proofs.FourteenCrossingProfiles.Five4523OrderCheck138

/-! Detection for the five-strand 4, 5, 2, 3 profile. -/

namespace Jones.FourteenCrossing.Five4523

open ThirteenCrossing

private def stemSizes : List Nat := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 6, 6, 12, 12, 12, 12, 12, 12, 12, 12]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [4,5,2,3] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [4,5,2,3] 3 :=
  fiveStemBatches_partition [4,5,2,3] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [4,5,2,3] = orders := by
  rw [ordersFor_eq_five_stem_batches [4,5,2,3] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [4,5,2,3]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 3,
      (orders.drop 3).take 0,
      (orders.drop 3).take 1,
      (orders.drop 4).take 9,
      (orders.drop 13).take 10,
      (orders.drop 23).take 10,
      (orders.drop 33).take 0,
      (orders.drop 33).take 0,
      (orders.drop 33).take 4,
      (orders.drop 37).take 2,
      (orders.drop 39).take 18,
      (orders.drop 57).take 12,
      (orders.drop 69).take 5,
      (orders.drop 74).take 8,
      (orders.drop 82).take 19,
      (orders.drop 101).take 8,
      (orders.drop 109).take 0,
      (orders.drop 109).take 30] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck12, stemCheck24, stemCheck36, stemCheck48, stemCheck60, stemCheck72,
      stemCheck84, stemCheck96, stemCheck108, stemCheck120, stemCheck132, stemCheck144, stemCheck150,
      stemCheck156, stemCheck168, stemCheck180, stemCheck192, stemCheck204, stemCheck216, stemCheck228,
      stemCheck240⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [4,5,2,3]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects3
  · exact rejects6
  · exact rejects9
  · exact rejects12
  · exact rejects15
  · exact rejects18
  · exact rejects21
  · exact rejects24
  · exact rejects27
  · exact rejects30
  · exact rejects33
  · exact rejects36
  · exact rejects39
  · exact rejects42
  · exact rejects45
  · exact rejects48
  · exact rejects51
  · exact rejects54
  · exact rejects57
  · exact rejects60
  · exact rejects63
  · exact rejects66
  · exact rejects69
  · exact rejects72
  · exact rejects75
  · exact rejects78
  · exact rejects81
  · exact rejects84
  · exact rejects87
  · exact rejects90
  · exact rejects93
  · exact rejects96
  · exact rejects99
  · exact rejects102
  · exact rejects105
  · exact rejects108
  · exact rejects111
  · exact rejects114
  · exact rejects117
  · exact rejects120
  · exact rejects123
  · exact rejects126
  · exact rejects129
  · exact rejects132
  · exact rejects135
  · exact rejects138

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [4,5,2,3]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five4523
