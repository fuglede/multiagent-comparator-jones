import Proofs.FourteenCrossingProfiles.Five2633StemCheck0
import Proofs.FourteenCrossingProfiles.Five2633StemCheck24
import Proofs.FourteenCrossingProfiles.Five2633StemCheck48
import Proofs.FourteenCrossingProfiles.Five2633StemCheck72
import Proofs.FourteenCrossingProfiles.Five2633StemCheck96
import Proofs.FourteenCrossingProfiles.Five2633StemCheck120
import Proofs.FourteenCrossingProfiles.Five2633StemCheck144
import Proofs.FourteenCrossingProfiles.Five2633StemCheck168
import Proofs.FourteenCrossingProfiles.Five2633StemCheck192
import Proofs.FourteenCrossingProfiles.Five2633StemCheck216
import Proofs.FourteenCrossingProfiles.Five2633StemCheck240
import Proofs.FourteenCrossingProfiles.Five2633StemCheck264
import Proofs.FourteenCrossingProfiles.Five2633StemCheck276
import Proofs.FourteenCrossingProfiles.Five2633StemCheck282
import Proofs.FourteenCrossingProfiles.Five2633StemCheck288
import Proofs.FourteenCrossingProfiles.Five2633StemCheck300
import Proofs.FourteenCrossingProfiles.Five2633StemCheck312
import Proofs.FourteenCrossingProfiles.Five2633StemCheck324
import Proofs.FourteenCrossingProfiles.Five2633StemCheck336
import Proofs.FourteenCrossingProfiles.Five2633StemCheck348
import Proofs.FourteenCrossingProfiles.Five2633StemCheck360
import Proofs.FourteenCrossingProfiles.Five2633StemCheck366
import Proofs.FourteenCrossingProfiles.Five2633StemCheck369
import Proofs.FourteenCrossingProfiles.Five2633StemCheck372
import Proofs.FourteenCrossingProfiles.Five2633OrderCheck0
import Proofs.FourteenCrossingProfiles.Five2633OrderCheck4

/-! Detection for the five-strand 2, 6, 3, 3 profile. -/

namespace Jones.FourteenCrossing.Five2633

open ThirteenCrossing

private def stemSizes : List Nat := [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 12, 6, 6, 12, 12, 12, 12, 12, 12, 6, 3, 3, 12]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [2,6,3,3] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [2,6,3,3] 3 :=
  fiveStemBatches_partition [2,6,3,3] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [2,6,3,3] = orders := by
  rw [ordersFor_eq_five_stem_batches [2,6,3,3] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [2,6,3,3]) = [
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
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 2,
      (orders.drop 2).take 2,
      (orders.drop 4).take 0,
      (orders.drop 4).take 4,
      (orders.drop 8).take 0,
      (orders.drop 8).take 0] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck24, stemCheck48, stemCheck72, stemCheck96, stemCheck120, stemCheck144,
      stemCheck168, stemCheck192, stemCheck216, stemCheck240, stemCheck264, stemCheck276, stemCheck282,
      stemCheck288, stemCheck300, stemCheck312, stemCheck324, stemCheck336, stemCheck348, stemCheck360,
      stemCheck366, stemCheck369, stemCheck372⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [2,6,3,3]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · exact rejects0
  · exact rejects4

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [2,6,3,3]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five2633
