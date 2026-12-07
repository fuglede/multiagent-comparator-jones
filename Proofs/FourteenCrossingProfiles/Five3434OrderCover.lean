import Proofs.FourteenCrossingProfiles.Five3434StemCheck0
import Proofs.FourteenCrossingProfiles.Five3434StemCheck12
import Proofs.FourteenCrossingProfiles.Five3434StemCheck24
import Proofs.FourteenCrossingProfiles.Five3434StemCheck36
import Proofs.FourteenCrossingProfiles.Five3434StemCheck48
import Proofs.FourteenCrossingProfiles.Five3434StemCheck60
import Proofs.FourteenCrossingProfiles.Five3434StemCheck72
import Proofs.FourteenCrossingProfiles.Five3434StemCheck78
import Proofs.FourteenCrossingProfiles.Five3434StemCheck84
import Proofs.FourteenCrossingProfiles.Five3434StemCheck96
import Proofs.FourteenCrossingProfiles.Five3434StemCheck108
import Proofs.FourteenCrossingProfiles.Five3434StemCheck120
import Proofs.FourteenCrossingProfiles.Five3434StemCheck132
import Proofs.FourteenCrossingProfiles.Five3434StemCheck138
import Proofs.FourteenCrossingProfiles.Five3434StemCheck144
import Proofs.FourteenCrossingProfiles.Five3434StemCheck156
import Proofs.FourteenCrossingProfiles.Five3434StemCheck162
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck0
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck6
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck9
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck12
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck18
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck19
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck21
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck24
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck30
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck33
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck36
import Proofs.FourteenCrossingProfiles.Five3434OrderCheck42

/-! Detection for the five-strand 3, 4, 3, 4 profile. -/

namespace Jones.FourteenCrossing.Five3434

open ThirteenCrossing

private def stemSizes : List Nat := [12, 12, 12, 12, 12, 12, 6, 6, 12, 12, 12, 12, 6, 6, 12, 6, 6]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [3,4,3,4] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [3,4,3,4] 3 :=
  fiveStemBatches_partition [3,4,3,4] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [3,4,3,4] = orders := by
  rw [ordersFor_eq_five_stem_batches [3,4,3,4] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [3,4,3,4]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 2,
      (orders.drop 2).take 4,
      (orders.drop 6).take 0,
      (orders.drop 6).take 0,
      (orders.drop 6).take 0,
      (orders.drop 6).take 6,
      (orders.drop 12).take 3,
      (orders.drop 15).take 1,
      (orders.drop 16).take 12,
      (orders.drop 28).take 6,
      (orders.drop 34).take 14] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck12, stemCheck24, stemCheck36, stemCheck48, stemCheck60, stemCheck72,
      stemCheck78, stemCheck84, stemCheck96, stemCheck108, stemCheck120, stemCheck132, stemCheck138,
      stemCheck144, stemCheck156, stemCheck162⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [3,4,3,4]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects6
  · exact rejects9
  · exact rejects12
  · exact rejects18
  · exact rejects19
  · exact rejects21
  · exact rejects24
  · exact rejects30
  · exact rejects33
  · exact rejects36
  · exact rejects42

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [3,4,3,4]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five3434
