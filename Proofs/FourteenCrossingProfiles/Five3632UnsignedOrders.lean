import Proofs.FourteenCrossingProfiles.Five3632StemCheck0
import Proofs.FourteenCrossingProfiles.Five3632StemCheck16
import Proofs.FourteenCrossingProfiles.Five3632StemCheck32
import Proofs.FourteenCrossingProfiles.Five3632StemCheck48
import Proofs.FourteenCrossingProfiles.Five3632StemCheck64
import Proofs.FourteenCrossingProfiles.Five3632StemCheck80
import Proofs.FourteenCrossingProfiles.Five3632StemCheck96
import Proofs.FourteenCrossingProfiles.Five3632StemCheck112
import Proofs.FourteenCrossingProfiles.Five3632StemCheck128
import Proofs.FourteenCrossingProfiles.Five3632StemCheck144
import Proofs.FourteenCrossingProfiles.Five3632StemCheck160
import Proofs.FourteenCrossingProfiles.Five3632StemCheck176
import Proofs.FourteenCrossingProfiles.Five3632StemCheck192
import Proofs.FourteenCrossingProfiles.Five3632StemCheck208
import Proofs.FourteenCrossingProfiles.Five3632StemCheck224
import Proofs.FourteenCrossingProfiles.Five3632StemCheck240
import Proofs.FourteenCrossingProfiles.Five3632StemCheck256
import Proofs.FourteenCrossingProfiles.Five3632StemCheck272
import Proofs.FourteenCrossingProfiles.Five3632StemCheck288
import Proofs.FourteenCrossingProfiles.Five3632StemCheck296
import Proofs.FourteenCrossingProfiles.Five3632StemCheck304
import Proofs.FourteenCrossingProfiles.Five3632StemCheck320
import Proofs.FourteenCrossingProfiles.Five3632StemCheck336
import Proofs.FourteenCrossingProfiles.Five3632StemCheck352
import Proofs.FourteenCrossingProfiles.Five3632StemCheck368
import Proofs.FourteenCrossingProfiles.Five3632StemCheck384
import Proofs.FourteenCrossingProfiles.Five3632StemCheck400
import Proofs.FourteenCrossingProfiles.Five3632StemCheck416
import Proofs.FourteenCrossingProfiles.Five3632StemCheck432
import Proofs.FourteenCrossingProfiles.Five3632StemCheck448
import Proofs.FourteenCrossingProfiles.Five3632StemCheck464
import Proofs.FourteenCrossingProfiles.Five3632StemCheck480
import Proofs.FourteenCrossingProfiles.Five3632StemCheck496
import Proofs.FourteenCrossingProfiles.Five3632StemCheck512
import Proofs.FourteenCrossingProfiles.Five3632StemCheck528
import Proofs.FourteenCrossingProfiles.Five3632StemCheck544
import Proofs.FourteenCrossingProfiles.Five3632StemCheck560
import Proofs.FourteenCrossingProfiles.Five3632StemCheck576
import Proofs.FourteenCrossingProfiles.Five3632StemCheck592
import Proofs.FourteenCrossingProfiles.Five3632StemCheck608
import Proofs.FourteenCrossingProfiles.Five3632StemCheck624
import Proofs.FourteenCrossingProfiles.Five3632StemCheck640
import Proofs.FourteenCrossingProfiles.Five3632StemCheck656
import Proofs.FourteenCrossingProfiles.Five3632StemCheck672
import Proofs.FourteenCrossingProfiles.Five3632StemCheck688
import Proofs.FourteenCrossingProfiles.Five3632StemCheck704
import Proofs.FourteenCrossingProfiles.Five3632StemCheck720
import Proofs.FourteenCrossingProfiles.Five3632StemCheck736
import Proofs.FourteenCrossingProfiles.Five3632StemCheck752
import Proofs.FourteenCrossingProfiles.Five3632StemCheck768
import Proofs.FourteenCrossingProfiles.Five3632StemCheck776
import Proofs.FourteenCrossingProfiles.Five3632StemCheck784
import Proofs.FourteenCrossingProfiles.Five3632StemCheck800
import Proofs.FourteenCrossingProfiles.Five3632StemCheck808
import Proofs.FourteenCrossingProfiles.Five3632StemCheck816
import Proofs.FourteenCrossingProfiles.Five3632StemCheck832
import Proofs.FourteenCrossingProfiles.Five3632StemCheck848
import Proofs.FourteenCrossingProfiles.Five3632StemCheck864
import Proofs.FourteenCrossingProfiles.Five3632StemCheck880
import Proofs.FourteenCrossingProfiles.Five3632StemCheck896
import Proofs.FourteenCrossingProfiles.Five3632StemCheck912
import Proofs.FourteenCrossingProfiles.Five3632StemCheck928
import Proofs.FourteenCrossingProfiles.Five3632StemCheck944
import Proofs.FourteenCrossingProfiles.Five3632StemCheck960
import Proofs.FourteenCrossingProfiles.Five3632StemCheck976
import Proofs.FourteenCrossingProfiles.Five3632StemCheck992
import Proofs.FourteenCrossingProfiles.Five3632StemCheck1008
import Proofs.FourteenCrossingProfiles.Five3632StemCheck1024
import Proofs.FourteenCrossingProfiles.Five3632StemCheck1040
import Proofs.FourteenCrossingProfiles.Five3632StemCheck1056
import Proofs.FourteenCrossingProfiles.Five3632StemCheck1072
import Proofs.FourteenCrossingProfiles.Five3632StemCheck1088
import Proofs.FourteenCrossingProfiles.Five3632StemCheck1104
import Proofs.FourteenCrossingProfiles.Five3632StemCheck1120

/-! Assembly of the full unsigned order list. -/

namespace Jones.FourteenCrossing.Five3632

open ThirteenCrossing

private def stemSizes : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 16, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [3,6,3,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [3,6,3,2] 3 :=
  fiveStemBatches_partition [3,6,3,2] stemSizes (by decide +kernel)

theorem orders_eq : ordersFor 4 [3,6,3,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [3,6,3,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [3,6,3,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 1,
      (orders.drop 1).take 0,
      (orders.drop 1).take 0,
      (orders.drop 1).take 0,
      (orders.drop 1).take 0,
      (orders.drop 1).take 3,
      (orders.drop 4).take 0,
      (orders.drop 4).take 0,
      (orders.drop 4).take 0,
      (orders.drop 4).take 14,
      (orders.drop 18).take 16,
      (orders.drop 34).take 12,
      (orders.drop 46).take 0,
      (orders.drop 46).take 0,
      (orders.drop 46).take 5,
      (orders.drop 51).take 33,
      (orders.drop 84).take 16,
      (orders.drop 100).take 0,
      (orders.drop 100).take 0,
      (orders.drop 100).take 0,
      (orders.drop 100).take 0,
      (orders.drop 100).take 0,
      (orders.drop 100).take 0,
      (orders.drop 100).take 1,
      (orders.drop 101).take 0,
      (orders.drop 101).take 3,
      (orders.drop 104).take 0,
      (orders.drop 104).take 0,
      (orders.drop 104).take 11,
      (orders.drop 115).take 16,
      (orders.drop 131).take 6,
      (orders.drop 137).take 0,
      (orders.drop 137).take 8,
      (orders.drop 145).take 28,
      (orders.drop 173).take 38,
      (orders.drop 211).take 6,
      (orders.drop 217).take 0,
      (orders.drop 217).take 0,
      (orders.drop 217).take 0,
      (orders.drop 217).take 0,
      (orders.drop 217).take 0,
      (orders.drop 217).take 3,
      (orders.drop 220).take 3,
      (orders.drop 223).take 12,
      (orders.drop 235).take 9,
      (orders.drop 244).take 13,
      (orders.drop 257).take 22,
      (orders.drop 279).take 0,
      (orders.drop 279).take 16,
      (orders.drop 295).take 26,
      (orders.drop 321).take 40,
      (orders.drop 361).take 6,
      (orders.drop 367).take 0,
      (orders.drop 367).take 0,
      (orders.drop 367).take 4,
      (orders.drop 371).take 4,
      (orders.drop 375).take 6,
      (orders.drop 381).take 10,
      (orders.drop 391).take 23,
      (orders.drop 414).take 31,
      (orders.drop 445).take 29,
      (orders.drop 474).take 19,
      (orders.drop 493).take 23,
      (orders.drop 516).take 31,
      (orders.drop 547).take 37,
      (orders.drop 584).take 9] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck16, stemCheck32, stemCheck48, stemCheck64, stemCheck80, stemCheck96,
      stemCheck112, stemCheck128, stemCheck144, stemCheck160, stemCheck176, stemCheck192, stemCheck208,
      stemCheck224, stemCheck240, stemCheck256, stemCheck272, stemCheck288, stemCheck296, stemCheck304,
      stemCheck320, stemCheck336, stemCheck352, stemCheck368, stemCheck384, stemCheck400, stemCheck416,
      stemCheck432, stemCheck448, stemCheck464, stemCheck480, stemCheck496, stemCheck512, stemCheck528,
      stemCheck544, stemCheck560, stemCheck576, stemCheck592, stemCheck608, stemCheck624, stemCheck640,
      stemCheck656, stemCheck672, stemCheck688, stemCheck704, stemCheck720, stemCheck736, stemCheck752,
      stemCheck768, stemCheck776, stemCheck784, stemCheck800, stemCheck808, stemCheck816, stemCheck832,
      stemCheck848, stemCheck864, stemCheck880, stemCheck896, stemCheck912, stemCheck928, stemCheck944,
      stemCheck960, stemCheck976, stemCheck992, stemCheck1008, stemCheck1024, stemCheck1040,
      stemCheck1056, stemCheck1072, stemCheck1088, stemCheck1104, stemCheck1120⟩
  rw [List.flatMap_def,verified]
  decide +kernel

end Jones.FourteenCrossing.Five3632
