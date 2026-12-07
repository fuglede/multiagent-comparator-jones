import Proofs.FourteenCrossingProfiles.Five3362StemCache
import Proofs.FourteenCrossingProfiles.Five3362StemCheck0
import Proofs.FourteenCrossingProfiles.Five3362StemCheck8
import Proofs.FourteenCrossingProfiles.Five3362StemCheck16
import Proofs.FourteenCrossingProfiles.Five3362StemCheck24
import Proofs.FourteenCrossingProfiles.Five3362StemCheck32
import Proofs.FourteenCrossingProfiles.Five3362StemCheck40
import Proofs.FourteenCrossingProfiles.Five3362StemCheck48
import Proofs.FourteenCrossingProfiles.Five3362StemCheck56
import Proofs.FourteenCrossingProfiles.Five3362StemCheck64
import Proofs.FourteenCrossingProfiles.Five3362StemCheck72
import Proofs.FourteenCrossingProfiles.Five3362StemCheck80
import Proofs.FourteenCrossingProfiles.Five3362StemCheck88
import Proofs.FourteenCrossingProfiles.Five3362StemCheck96
import Proofs.FourteenCrossingProfiles.Five3362StemCheck104
import Proofs.FourteenCrossingProfiles.Five3362StemCheck112
import Proofs.FourteenCrossingProfiles.Five3362StemCheck120
import Proofs.FourteenCrossingProfiles.Five3362StemCheck128
import Proofs.FourteenCrossingProfiles.Five3362StemCheck136
import Proofs.FourteenCrossingProfiles.Five3362StemCheck144
import Proofs.FourteenCrossingProfiles.Five3362StemCheck152
import Proofs.FourteenCrossingProfiles.Five3362StemCheck160
import Proofs.FourteenCrossingProfiles.Five3362StemCheck168
import Proofs.FourteenCrossingProfiles.Five3362StemCheck176
import Proofs.FourteenCrossingProfiles.Five3362StemCheck184
import Proofs.FourteenCrossingProfiles.Five3362StemCheck192
import Proofs.FourteenCrossingProfiles.Five3362StemCheck200
import Proofs.FourteenCrossingProfiles.Five3362StemCheck208
import Proofs.FourteenCrossingProfiles.Five3362StemCheck216
import Proofs.FourteenCrossingProfiles.Five3362StemCheck220
import Proofs.FourteenCrossingProfiles.Five3362StemCheck224

/-! Assembly of the full unsigned order list. -/

namespace Jones.FourteenCrossing.Five3362

open ThirteenCrossing

private def stemSizes : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 8]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [3,3,6,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [3,3,6,2] 3 :=
  fiveStemBatches_partition [3,3,6,2] stemSizes (by
    rw [stemTable_eq]
    decide +kernel)

theorem orders_eq : ordersFor 4 [3,3,6,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [3,3,6,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [3,3,6,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 2,
      (orders.drop 2).take 3,
      (orders.drop 5).take 1,
      (orders.drop 6).take 1,
      (orders.drop 7).take 6,
      (orders.drop 13).take 0,
      (orders.drop 13).take 0,
      (orders.drop 13).take 0,
      (orders.drop 13).take 8,
      (orders.drop 21).take 28,
      (orders.drop 49).take 54,
      (orders.drop 103).take 51,
      (orders.drop 154).take 70,
      (orders.drop 224).take 75,
      (orders.drop 299).take 63,
      (orders.drop 362).take 0,
      (orders.drop 362).take 24,
      (orders.drop 386).take 38,
      (orders.drop 424).take 39,
      (orders.drop 463).take 54,
      (orders.drop 517).take 64,
      (orders.drop 581).take 67,
      (orders.drop 648).take 69,
      (orders.drop 717).take 45,
      (orders.drop 762).take 39,
      (orders.drop 801).take 12] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck8, stemCheck16, stemCheck24, stemCheck32, stemCheck40, stemCheck48,
      stemCheck56, stemCheck64, stemCheck72, stemCheck80, stemCheck88, stemCheck96, stemCheck104,
      stemCheck112, stemCheck120, stemCheck128, stemCheck136, stemCheck144, stemCheck152, stemCheck160,
      stemCheck168, stemCheck176, stemCheck184, stemCheck192, stemCheck200, stemCheck208, stemCheck216,
      stemCheck220, stemCheck224⟩
  rw [List.flatMap_def,verified]
  decide +kernel

end Jones.FourteenCrossing.Five3362
