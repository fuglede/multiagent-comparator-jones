import Proofs.FourteenCrossingProfiles.Five2732StemCheck0
import Proofs.FourteenCrossingProfiles.Five2732StemCheck32
import Proofs.FourteenCrossingProfiles.Five2732StemCheck64
import Proofs.FourteenCrossingProfiles.Five2732StemCheck76
import Proofs.FourteenCrossingProfiles.Five2732StemCheck88
import Proofs.FourteenCrossingProfiles.Five2732StemCheck96
import Proofs.FourteenCrossingProfiles.Five2732StemCheck128
import Proofs.FourteenCrossingProfiles.Five2732StemCheck160
import Proofs.FourteenCrossingProfiles.Five2732StemCheck192
import Proofs.FourteenCrossingProfiles.Five2732StemCheck224
import Proofs.FourteenCrossingProfiles.Five2732StemCheck256
import Proofs.FourteenCrossingProfiles.Five2732StemCheck268
import Proofs.FourteenCrossingProfiles.Five2732StemCheck280
import Proofs.FourteenCrossingProfiles.Five2732StemCheck288
import Proofs.FourteenCrossingProfiles.Five2732StemCheck320
import Proofs.FourteenCrossingProfiles.Five2732StemCheck352
import Proofs.FourteenCrossingProfiles.Five2732StemCheck384
import Proofs.FourteenCrossingProfiles.Five2732StemCheck396
import Proofs.FourteenCrossingProfiles.Five2732StemCheck408
import Proofs.FourteenCrossingProfiles.Five2732StemCheck416
import Proofs.FourteenCrossingProfiles.Five2732StemCheck428
import Proofs.FourteenCrossingProfiles.Five2732StemCheck440
import Proofs.FourteenCrossingProfiles.Five2732StemCheck448
import Proofs.FourteenCrossingProfiles.Five2732StemCheck480
import Proofs.FourteenCrossingProfiles.Five2732StemCheck512
import Proofs.FourteenCrossingProfiles.Five2732StemCheck544
import Proofs.FourteenCrossingProfiles.Five2732StemCheck556
import Proofs.FourteenCrossingProfiles.Five2732StemCheck568
import Proofs.FourteenCrossingProfiles.Five2732StemCheck576
import Proofs.FourteenCrossingProfiles.Five2732StemCheck588
import Proofs.FourteenCrossingProfiles.Five2732StemCheck600
import Proofs.FourteenCrossingProfiles.Five2732StemCheck608
import Proofs.FourteenCrossingProfiles.Five2732StemCheck620
import Proofs.FourteenCrossingProfiles.Five2732StemCheck632
import Proofs.FourteenCrossingProfiles.Five2732StemCheck640
import Proofs.FourteenCrossingProfiles.Five2732StemCheck652
import Proofs.FourteenCrossingProfiles.Five2732StemCheck664
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck0
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck2
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck4
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck8
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck12
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck14
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck16
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck20
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck24
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck28
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck32
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck36
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck40
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck44
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck48
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck52
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck56
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck60
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck64
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck68
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck72
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck76
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck80
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck84
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck88
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck92
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck96
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck100
import Proofs.FourteenCrossingProfiles.Five2732OrderCheck104

/-! Detection for the five-strand 2, 7, 3, 2 profile. -/

namespace Jones.FourteenCrossing.Five2732

open ThirteenCrossing

private def stemSizes : List Nat := [32, 32, 12, 12, 8, 32, 32, 32, 32, 32, 12, 12, 8, 32, 32, 32, 12, 12, 8, 12, 12, 8, 32, 32, 32, 12, 12, 8, 12, 12, 8, 12, 12, 8, 12, 12, 8]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [2,7,3,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [2,7,3,2] 3 :=
  fiveStemBatches_partition [2,7,3,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [2,7,3,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [2,7,3,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [2,7,3,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 5,
      (orders.drop 5).take 3,
      (orders.drop 8).take 0,
      (orders.drop 8).take 1,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 1,
      (orders.drop 10).take 1,
      (orders.drop 11).take 2,
      (orders.drop 13).take 0,
      (orders.drop 13).take 2,
      (orders.drop 15).take 3,
      (orders.drop 18).take 0,
      (orders.drop 18).take 0,
      (orders.drop 18).take 0,
      (orders.drop 18).take 0,
      (orders.drop 18).take 0,
      (orders.drop 18).take 0,
      (orders.drop 18).take 0,
      (orders.drop 18).take 0,
      (orders.drop 18).take 8,
      (orders.drop 26).take 0,
      (orders.drop 26).take 17,
      (orders.drop 43).take 13,
      (orders.drop 56).take 12,
      (orders.drop 68).take 21,
      (orders.drop 89).take 16,
      (orders.drop 105).take 0] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck32, stemCheck64, stemCheck76, stemCheck88, stemCheck96, stemCheck128,
      stemCheck160, stemCheck192, stemCheck224, stemCheck256, stemCheck268, stemCheck280, stemCheck288,
      stemCheck320, stemCheck352, stemCheck384, stemCheck396, stemCheck408, stemCheck416, stemCheck428,
      stemCheck440, stemCheck448, stemCheck480, stemCheck512, stemCheck544, stemCheck556, stemCheck568,
      stemCheck576, stemCheck588, stemCheck600, stemCheck608, stemCheck620, stemCheck632, stemCheck640,
      stemCheck652, stemCheck664⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [2,7,3,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects2
  · exact rejects4
  · exact rejects8
  · exact rejects12
  · exact rejects14
  · exact rejects16
  · exact rejects20
  · exact rejects24
  · exact rejects28
  · exact rejects32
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

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [2,7,3,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five2732
