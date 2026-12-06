import Proofs.FourteenCrossingProfiles.Five2462StemCheck0
import Proofs.FourteenCrossingProfiles.Five2462StemCheck8
import Proofs.FourteenCrossingProfiles.Five2462StemCheck16
import Proofs.FourteenCrossingProfiles.Five2462StemCheck24
import Proofs.FourteenCrossingProfiles.Five2462StemCheck32
import Proofs.FourteenCrossingProfiles.Five2462StemCheck40
import Proofs.FourteenCrossingProfiles.Five2462StemCheck48
import Proofs.FourteenCrossingProfiles.Five2462StemCheck56
import Proofs.FourteenCrossingProfiles.Five2462StemCheck64
import Proofs.FourteenCrossingProfiles.Five2462StemCheck72
import Proofs.FourteenCrossingProfiles.Five2462StemCheck80
import Proofs.FourteenCrossingProfiles.Five2462StemCheck88
import Proofs.FourteenCrossingProfiles.Five2462StemCheck96
import Proofs.FourteenCrossingProfiles.Five2462StemCheck104
import Proofs.FourteenCrossingProfiles.Five2462StemCheck112
import Proofs.FourteenCrossingProfiles.Five2462StemCheck120
import Proofs.FourteenCrossingProfiles.Five2462StemCheck128
import Proofs.FourteenCrossingProfiles.Five2462StemCheck136
import Proofs.FourteenCrossingProfiles.Five2462StemCheck144
import Proofs.FourteenCrossingProfiles.Five2462StemCheck152
import Proofs.FourteenCrossingProfiles.Five2462StemCheck160
import Proofs.FourteenCrossingProfiles.Five2462StemCheck164
import Proofs.FourteenCrossingProfiles.Five2462StemCheck168
import Proofs.FourteenCrossingProfiles.Five2462StemCheck176
import Proofs.FourteenCrossingProfiles.Five2462StemCheck184
import Proofs.FourteenCrossingProfiles.Five2462StemCheck192
import Proofs.FourteenCrossingProfiles.Five2462StemCheck196
import Proofs.FourteenCrossingProfiles.Five2462StemCheck200
import Proofs.FourteenCrossingProfiles.Five2462StemCheck208
import Proofs.FourteenCrossingProfiles.Five2462StemCheck216
import Proofs.FourteenCrossingProfiles.Five2462StemCheck224
import Proofs.FourteenCrossingProfiles.Five2462StemCheck232
import Proofs.FourteenCrossingProfiles.Five2462StemCheck240
import Proofs.FourteenCrossingProfiles.Five2462StemCheck248
import Proofs.FourteenCrossingProfiles.Five2462StemCheck256
import Proofs.FourteenCrossingProfiles.Five2462StemCheck264
import Proofs.FourteenCrossingProfiles.Five2462StemCheck272
import Proofs.FourteenCrossingProfiles.Five2462StemCheck280
import Proofs.FourteenCrossingProfiles.Five2462StemCheck288
import Proofs.FourteenCrossingProfiles.Five2462StemCheck296
import Proofs.FourteenCrossingProfiles.Five2462StemCheck304
import Proofs.FourteenCrossingProfiles.Five2462StemCheck312
import Proofs.FourteenCrossingProfiles.Five2462StemCheck320
import Proofs.FourteenCrossingProfiles.Five2462StemCheck328
import Proofs.FourteenCrossingProfiles.Five2462StemCheck336
import Proofs.FourteenCrossingProfiles.Five2462StemCheck344
import Proofs.FourteenCrossingProfiles.Five2462StemCheck352
import Proofs.FourteenCrossingProfiles.Five2462StemCheck360
import Proofs.FourteenCrossingProfiles.Five2462StemCheck368
import Proofs.FourteenCrossingProfiles.Five2462StemCheck376
import Proofs.FourteenCrossingProfiles.Five2462StemCheck384
import Proofs.FourteenCrossingProfiles.Five2462StemCheck392
import Proofs.FourteenCrossingProfiles.Five2462StemCheck400
import Proofs.FourteenCrossingProfiles.Five2462StemCheck408
import Proofs.FourteenCrossingProfiles.Five2462StemCheck416
import Proofs.FourteenCrossingProfiles.Five2462StemCheck424
import Proofs.FourteenCrossingProfiles.Five2462StemCheck432
import Proofs.FourteenCrossingProfiles.Five2462StemCheck440
import Proofs.FourteenCrossingProfiles.Five2462StemCheck448
import Proofs.FourteenCrossingProfiles.Five2462StemCheck456
import Proofs.FourteenCrossingProfiles.Five2462StemCheck464
import Proofs.FourteenCrossingProfiles.Five2462StemCheck472
import Proofs.FourteenCrossingProfiles.Five2462StemCheck480
import Proofs.FourteenCrossingProfiles.Five2462StemCheck488
import Proofs.FourteenCrossingProfiles.Five2462StemCheck496
import Proofs.FourteenCrossingProfiles.Five2462StemCheck504
import Proofs.FourteenCrossingProfiles.Five2462StemCheck512
import Proofs.FourteenCrossingProfiles.Five2462StemCheck520
import Proofs.FourteenCrossingProfiles.Five2462StemCheck528
import Proofs.FourteenCrossingProfiles.Five2462StemCheck532
import Proofs.FourteenCrossingProfiles.Five2462StemCheck536
import Proofs.FourteenCrossingProfiles.Five2462StemCheck544
import Proofs.FourteenCrossingProfiles.Five2462StemCheck548
import Proofs.FourteenCrossingProfiles.Five2462StemCheck552
import Proofs.FourteenCrossingProfiles.Five2462StemCheck556
import Proofs.FourteenCrossingProfiles.Five2462StemCheck560
import Proofs.FourteenCrossingProfiles.Five2462StemCheck564
import Proofs.FourteenCrossingProfiles.Five2462StemCheck568
import Proofs.FourteenCrossingProfiles.Five2462StemCheck576
import Proofs.FourteenCrossingProfiles.Five2462StemCheck580
import Proofs.FourteenCrossingProfiles.Five2462StemCheck584
import Proofs.FourteenCrossingProfiles.Five2462StemCheck588
import Proofs.FourteenCrossingProfiles.Five2462StemCheck592
import Proofs.FourteenCrossingProfiles.Five2462StemCheck596

/-! Assembly of the full unsigned order list. -/

namespace Jones.FourteenCrossing.Five2462

open ThirteenCrossing

private def stemSizes : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 8, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [2,4,6,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [2,4,6,2] 3 :=
  fiveStemBatches_partition [2,4,6,2] stemSizes (by decide +kernel)

theorem orders_eq : ordersFor 4 [2,4,6,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [2,4,6,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [2,4,6,2]) = [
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
      (orders.drop 0).take 3,
      (orders.drop 3).take 0,
      (orders.drop 3).take 0,
      (orders.drop 3).take 0,
      (orders.drop 3).take 0,
      (orders.drop 3).take 1,
      (orders.drop 4).take 2,
      (orders.drop 6).take 1,
      (orders.drop 7).take 1,
      (orders.drop 8).take 0,
      (orders.drop 8).take 1,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 0,
      (orders.drop 9).take 3,
      (orders.drop 12).take 0,
      (orders.drop 12).take 5,
      (orders.drop 17).take 4,
      (orders.drop 21).take 9,
      (orders.drop 30).take 2,
      (orders.drop 32).take 4,
      (orders.drop 36).take 13,
      (orders.drop 49).take 4,
      (orders.drop 53).take 12,
      (orders.drop 65).take 19,
      (orders.drop 84).take 12,
      (orders.drop 96).take 23,
      (orders.drop 119).take 6,
      (orders.drop 125).take 8,
      (orders.drop 133).take 8,
      (orders.drop 141).take 5,
      (orders.drop 146).take 13,
      (orders.drop 159).take 8,
      (orders.drop 167).take 22,
      (orders.drop 189).take 15,
      (orders.drop 204).take 12,
      (orders.drop 216).take 13,
      (orders.drop 229).take 23,
      (orders.drop 252).take 8,
      (orders.drop 260).take 17,
      (orders.drop 277).take 27] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck8, stemCheck16, stemCheck24, stemCheck32, stemCheck40, stemCheck48,
      stemCheck56, stemCheck64, stemCheck72, stemCheck80, stemCheck88, stemCheck96, stemCheck104,
      stemCheck112, stemCheck120, stemCheck128, stemCheck136, stemCheck144, stemCheck152, stemCheck160,
      stemCheck164, stemCheck168, stemCheck176, stemCheck184, stemCheck192, stemCheck196, stemCheck200,
      stemCheck208, stemCheck216, stemCheck224, stemCheck232, stemCheck240, stemCheck248, stemCheck256,
      stemCheck264, stemCheck272, stemCheck280, stemCheck288, stemCheck296, stemCheck304, stemCheck312,
      stemCheck320, stemCheck328, stemCheck336, stemCheck344, stemCheck352, stemCheck360, stemCheck368,
      stemCheck376, stemCheck384, stemCheck392, stemCheck400, stemCheck408, stemCheck416, stemCheck424,
      stemCheck432, stemCheck440, stemCheck448, stemCheck456, stemCheck464, stemCheck472, stemCheck480,
      stemCheck488, stemCheck496, stemCheck504, stemCheck512, stemCheck520, stemCheck528, stemCheck532,
      stemCheck536, stemCheck544, stemCheck548, stemCheck552, stemCheck556, stemCheck560, stemCheck564,
      stemCheck568, stemCheck576, stemCheck580, stemCheck584, stemCheck588, stemCheck592, stemCheck596⟩
  rw [List.flatMap_def,verified]
  decide +kernel

end Jones.FourteenCrossing.Five2462
