import Proofs.FourteenCrossingProfiles.Five4244StemCheck0
import Proofs.FourteenCrossingProfiles.Five4244StemCheck5
import Proofs.FourteenCrossingProfiles.Five4244StemCheck10
import Proofs.FourteenCrossingProfiles.Five4244StemCheck12
import Proofs.FourteenCrossingProfiles.Five4244StemCheck13
import Proofs.FourteenCrossingProfiles.Five4244StemCheck14
import Proofs.FourteenCrossingProfiles.Five4244StemCheck15
import Proofs.FourteenCrossingProfiles.Five4244StemCheck16
import Proofs.FourteenCrossingProfiles.Five4244StemCheck17
import Proofs.FourteenCrossingProfiles.Five4244StemCheck18
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck0
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck2
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck3
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck5
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck7
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck8
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck10
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck12
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck13
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck15
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck17
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck18
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck20
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck22
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck23
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck25
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck27
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck28
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck30
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck32
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck33
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck35
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck37
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck38
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck40
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck42
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck43
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck45
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck47
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck48
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck50
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck52
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck53
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck55
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck57
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck58
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck60
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck62
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck63
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck65
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck67
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck68
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck70
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck72
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck73
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck75
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck77
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck78
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck80
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck85
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck87
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck88
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck90
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck92
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck93
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck95
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck97
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck98
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck100
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck102
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck103
import Proofs.FourteenCrossingProfiles.Five4244OrderCheck105

/-! Detection for the five-strand 4, 2, 4, 4 profile. -/

namespace Jones.FourteenCrossing.Five4244

open ThirteenCrossing

private def stemSizes : List Nat := [5, 5, 2, 1, 1, 1, 1, 1, 1, 2]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [4,2,4,4] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [4,2,4,4] 3 :=
  fiveStemBatches_partition [4,2,4,4] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [4,2,4,4] = orders := by
  rw [ordersFor_eq_five_stem_batches [4,2,4,4] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [4,2,4,4]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 5,
      (orders.drop 5).take 8,
      (orders.drop 13).take 28,
      (orders.drop 41).take 9,
      (orders.drop 50).take 28,
      (orders.drop 78).take 28,
      (orders.drop 106).take 0] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck5, stemCheck10, stemCheck12, stemCheck13, stemCheck14, stemCheck15,
      stemCheck16, stemCheck17, stemCheck18⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [4,2,4,4]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects2
  · exact rejects3
  · exact rejects5
  · exact rejects7
  · exact rejects8
  · exact rejects10
  · exact rejects12
  · exact rejects13
  · exact rejects15
  · exact rejects17
  · exact rejects18
  · exact rejects20
  · exact rejects22
  · exact rejects23
  · exact rejects25
  · exact rejects27
  · exact rejects28
  · exact rejects30
  · exact rejects32
  · exact rejects33
  · exact rejects35
  · exact rejects37
  · exact rejects38
  · exact rejects40
  · exact rejects42
  · exact rejects43
  · exact rejects45
  · exact rejects47
  · exact rejects48
  · exact rejects50
  · exact rejects52
  · exact rejects53
  · exact rejects55
  · exact rejects57
  · exact rejects58
  · exact rejects60
  · exact rejects62
  · exact rejects63
  · exact rejects65
  · exact rejects67
  · exact rejects68
  · exact rejects70
  · exact rejects72
  · exact rejects73
  · exact rejects75
  · exact rejects77
  · exact rejects78
  · exact rejects80
  · exact rejects85
  · exact rejects87
  · exact rejects88
  · exact rejects90
  · exact rejects92
  · exact rejects93
  · exact rejects95
  · exact rejects97
  · exact rejects98
  · exact rejects100
  · exact rejects102
  · exact rejects103
  · exact rejects105

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [4,2,4,4]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five4244
