import Proofs.FourteenCrossingProfiles.Five6332StemCheck0
import Proofs.FourteenCrossingProfiles.Five6332StemCheck10
import Proofs.FourteenCrossingProfiles.Five6332StemCheck20
import Proofs.FourteenCrossingProfiles.Five6332StemCheck30
import Proofs.FourteenCrossingProfiles.Five6332StemCheck40
import Proofs.FourteenCrossingProfiles.Five6332StemCheck50
import Proofs.FourteenCrossingProfiles.Five6332StemCheck60
import Proofs.FourteenCrossingProfiles.Five6332StemCheck70
import Proofs.FourteenCrossingProfiles.Five6332StemCheck80
import Proofs.FourteenCrossingProfiles.Five6332StemCheck90
import Proofs.FourteenCrossingProfiles.Five6332StemCheck100
import Proofs.FourteenCrossingProfiles.Five6332StemCheck110
import Proofs.FourteenCrossingProfiles.Five6332StemCheck120
import Proofs.FourteenCrossingProfiles.Five6332StemCheck130
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck0
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck2
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck4
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck5
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck6
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck8
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck10
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck12
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck14
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck15
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck16
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck17
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck18
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck20
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck22
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck24
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck25
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck26
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck28
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck30
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck32
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck34
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck36
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck38
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck39
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck40
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck42
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck44
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck46
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck48
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck54
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck56
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck58
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck60
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck62
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck64
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck66
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck68
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck70
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck72
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck78
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck80
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck82
import Proofs.FourteenCrossingProfiles.Five6332OrderCheck84

/-! Detection for the five-strand 6, 3, 3, 2 profile. -/

namespace Jones.FourteenCrossing.Five6332

open ThirteenCrossing

private def stemSizes : List Nat := [10,10,10,10,10,10,10,10,10,10,10,10,10,10]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [6,3,3,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [6,3,3,2] 3 :=
  fiveStemBatches_partition [6,3,3,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [6,3,3,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [6,3,3,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [6,3,3,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 1,
      (orders.drop 1).take 0,
      (orders.drop 1).take 9,
      (orders.drop 10).take 3,
      (orders.drop 13).take 0,
      (orders.drop 13).take 17,
      (orders.drop 30).take 7,
      (orders.drop 37).take 12,
      (orders.drop 49).take 11,
      (orders.drop 60).take 5,
      (orders.drop 65).take 3,
      (orders.drop 68).take 0,
      (orders.drop 68).take 18] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck10, stemCheck20, stemCheck30, stemCheck40, stemCheck50, stemCheck60,
      stemCheck70, stemCheck80, stemCheck90, stemCheck100, stemCheck110, stemCheck120, stemCheck130⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [6,3,3,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects2
  · exact rejects4
  · exact rejects5
  · exact rejects6
  · exact rejects8
  · exact rejects10
  · exact rejects12
  · exact rejects14
  · exact rejects15
  · exact rejects16
  · exact rejects17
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
  · exact rejects39
  · exact rejects40
  · exact rejects42
  · exact rejects44
  · exact rejects46
  · exact rejects48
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
  · exact rejects78
  · exact rejects80
  · exact rejects82
  · exact rejects84

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [6,3,3,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five6332
