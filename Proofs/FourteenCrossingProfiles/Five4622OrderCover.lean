import Proofs.FourteenCrossingProfiles.Five4622StemCheck0
import Proofs.FourteenCrossingProfiles.Five4622StemCheck20
import Proofs.FourteenCrossingProfiles.Five4622StemCheck40
import Proofs.FourteenCrossingProfiles.Five4622StemCheck60
import Proofs.FourteenCrossingProfiles.Five4622StemCheck70
import Proofs.FourteenCrossingProfiles.Five4622StemCheck80
import Proofs.FourteenCrossingProfiles.Five4622StemCheck100
import Proofs.FourteenCrossingProfiles.Five4622StemCheck120
import Proofs.FourteenCrossingProfiles.Five4622StemCheck140
import Proofs.FourteenCrossingProfiles.Five4622StemCheck160
import Proofs.FourteenCrossingProfiles.Five4622StemCheck170
import Proofs.FourteenCrossingProfiles.Five4622StemCheck180
import Proofs.FourteenCrossingProfiles.Five4622StemCheck200
import Proofs.FourteenCrossingProfiles.Five4622StemCheck220
import Proofs.FourteenCrossingProfiles.Five4622StemCheck240
import Proofs.FourteenCrossingProfiles.Five4622StemCheck260
import Proofs.FourteenCrossingProfiles.Five4622StemCheck280
import Proofs.FourteenCrossingProfiles.Five4622StemCheck300
import Proofs.FourteenCrossingProfiles.Five4622StemCheck320
import Proofs.FourteenCrossingProfiles.Five4622StemCheck330
import Proofs.FourteenCrossingProfiles.Five4622StemCheck340
import Proofs.FourteenCrossingProfiles.Five4622StemCheck360
import Proofs.FourteenCrossingProfiles.Five4622StemCheck370
import Proofs.FourteenCrossingProfiles.Five4622StemCheck380
import Proofs.FourteenCrossingProfiles.Five4622StemCheck400
import Proofs.FourteenCrossingProfiles.Five4622StemCheck420
import Proofs.FourteenCrossingProfiles.Five4622StemCheck430
import Proofs.FourteenCrossingProfiles.Five4622StemCheck440
import Proofs.FourteenCrossingProfiles.Five4622StemCheck450
import Proofs.FourteenCrossingProfiles.Five4622StemCheck460
import Proofs.FourteenCrossingProfiles.Five4622StemCheck480
import Proofs.FourteenCrossingProfiles.Five4622StemCheck500
import Proofs.FourteenCrossingProfiles.Five4622StemCheck520
import Proofs.FourteenCrossingProfiles.Five4622StemCheck530
import Proofs.FourteenCrossingProfiles.Five4622StemCheck540
import Proofs.FourteenCrossingProfiles.Five4622StemCheck560
import Proofs.FourteenCrossingProfiles.Five4622StemCheck580
import Proofs.FourteenCrossingProfiles.Five4622StemCheck590
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck0
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck5
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck10
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck15
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck20
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck25
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck30
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck35
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck40
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck45
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck50
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck55
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck60
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck65
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck70
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck75
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck80
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck85
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck90
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck95
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck100
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck105
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck110
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck115
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck120
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck125
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck130
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck135
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck140
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck145
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck150
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck155
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck157
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck160
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck165
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck167
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck170
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck175
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck180
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck185
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck190
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck195
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck200
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck205
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck210
import Proofs.FourteenCrossingProfiles.Five4622OrderCheck215

/-! Detection for the five-strand 4, 6, 2, 2 profile. -/

namespace Jones.FourteenCrossing.Five4622

open ThirteenCrossing

private def stemSizes : List Nat := [20, 20, 20, 10, 10, 20, 20, 20, 20, 10, 10, 20, 20, 20, 20, 20, 20, 20, 10, 10, 20, 10, 10, 20, 20, 10, 10, 10, 10, 20, 20, 20, 10, 10, 20, 20, 10, 10]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [4,6,2,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [4,6,2,2] 3 :=
  fiveStemBatches_partition [4,6,2,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [4,6,2,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [4,6,2,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [4,6,2,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 3,
      (orders.drop 3).take 10,
      (orders.drop 13).take 0,
      (orders.drop 13).take 9,
      (orders.drop 22).take 0,
      (orders.drop 22).take 0,
      (orders.drop 22).take 8,
      (orders.drop 30).take 10,
      (orders.drop 40).take 0,
      (orders.drop 40).take 10,
      (orders.drop 50).take 0,
      (orders.drop 50).take 0,
      (orders.drop 50).take 0,
      (orders.drop 50).take 17,
      (orders.drop 67).take 0,
      (orders.drop 67).take 11,
      (orders.drop 78).take 0,
      (orders.drop 78).take 12,
      (orders.drop 90).take 18,
      (orders.drop 108).take 0,
      (orders.drop 108).take 0,
      (orders.drop 108).take 0,
      (orders.drop 108).take 7,
      (orders.drop 115).take 6,
      (orders.drop 121).take 17,
      (orders.drop 138).take 0,
      (orders.drop 138).take 20,
      (orders.drop 158).take 0,
      (orders.drop 158).take 12,
      (orders.drop 170).take 18,
      (orders.drop 188).take 0,
      (orders.drop 188).take 0,
      (orders.drop 188).take 12,
      (orders.drop 200).take 18] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck20, stemCheck40, stemCheck60, stemCheck70, stemCheck80, stemCheck100,
      stemCheck120, stemCheck140, stemCheck160, stemCheck170, stemCheck180, stemCheck200, stemCheck220,
      stemCheck240, stemCheck260, stemCheck280, stemCheck300, stemCheck320, stemCheck330, stemCheck340,
      stemCheck360, stemCheck370, stemCheck380, stemCheck400, stemCheck420, stemCheck430, stemCheck440,
      stemCheck450, stemCheck460, stemCheck480, stemCheck500, stemCheck520, stemCheck530, stemCheck540,
      stemCheck560, stemCheck580, stemCheck590⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [4,6,2,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects5
  · exact rejects10
  · exact rejects15
  · exact rejects20
  · exact rejects25
  · exact rejects30
  · exact rejects35
  · exact rejects40
  · exact rejects45
  · exact rejects50
  · exact rejects55
  · exact rejects60
  · exact rejects65
  · exact rejects70
  · exact rejects75
  · exact rejects80
  · exact rejects85
  · exact rejects90
  · exact rejects95
  · exact rejects100
  · exact rejects105
  · exact rejects110
  · exact rejects115
  · exact rejects120
  · exact rejects125
  · exact rejects130
  · exact rejects135
  · exact rejects140
  · exact rejects145
  · exact rejects150
  · exact rejects155
  · exact rejects157
  · exact rejects160
  · exact rejects165
  · exact rejects167
  · exact rejects170
  · exact rejects175
  · exact rejects180
  · exact rejects185
  · exact rejects190
  · exact rejects195
  · exact rejects200
  · exact rejects205
  · exact rejects210
  · exact rejects215

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [4,6,2,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five4622
