import Proofs.FourteenCrossingProfiles.Five3263StemCheck0
import Proofs.FourteenCrossingProfiles.Five3263StemCheck2
import Proofs.FourteenCrossingProfiles.Five3263StemCheck4
import Proofs.FourteenCrossingProfiles.Five3263StemCheck5
import Proofs.FourteenCrossingProfiles.Five3263StemCheck6
import Proofs.FourteenCrossingProfiles.Five3263StemCheck8
import Proofs.FourteenCrossingProfiles.Five3263StemCheck9
import Proofs.FourteenCrossingProfiles.Five3263StemCheck10
import Proofs.FourteenCrossingProfiles.Five3263StemCheck12
import Proofs.FourteenCrossingProfiles.Five3263StemCheck13
import Proofs.FourteenCrossingProfiles.Five3263StemCheck14
import Proofs.FourteenCrossingProfiles.Five3263StemCheck16
import Proofs.FourteenCrossingProfiles.Five3263StemCheck17
import Proofs.FourteenCrossingProfiles.Five3263StemCheck18
import Proofs.FourteenCrossingProfiles.Five3263StemCheck19

/-! Assembly of the full unsigned order list. -/

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

private def stemSizes : List Nat := [2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [3,2,6,3] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [3,2,6,3] 3 :=
  fiveStemBatches_partition [3,2,6,3] stemSizes (by decide +kernel)

theorem orders_eq : ordersFor 4 [3,2,6,3] = orders := by
  rw [ordersFor_eq_five_stem_batches [3,2,6,3] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [3,2,6,3]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 1,
      (orders.drop 1).take 7,
      (orders.drop 8).take 6,
      (orders.drop 14).take 54,
      (orders.drop 68).take 8,
      (orders.drop 76).take 12,
      (orders.drop 88).take 8,
      (orders.drop 96).take 13,
      (orders.drop 109).take 55,
      (orders.drop 164).take 12,
      (orders.drop 176).take 8,
      (orders.drop 184).take 54] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck2, stemCheck4, stemCheck5, stemCheck6, stemCheck8, stemCheck9,
      stemCheck10, stemCheck12, stemCheck13, stemCheck14, stemCheck16, stemCheck17, stemCheck18,
      stemCheck19⟩
  rw [List.flatMap_def,verified]
  decide +kernel

end Jones.FourteenCrossing.Five3263
