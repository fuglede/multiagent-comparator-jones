import Proofs.FourteenCrossingProfiles.Five2282StemCheck0
import Proofs.FourteenCrossingProfiles.Five2282StemCheck5
import Proofs.FourteenCrossingProfiles.Five2282StemCheck10
import Proofs.FourteenCrossingProfiles.Five2282StemCheck12
import Proofs.FourteenCrossingProfiles.Five2282StemCheck15
import Proofs.FourteenCrossingProfiles.Five2282StemCheck17
import Proofs.FourteenCrossingProfiles.Five2282StemCheck20
import Proofs.FourteenCrossingProfiles.Five2282StemCheck22
import Proofs.FourteenCrossingProfiles.Five2282StemCheck23
import Proofs.FourteenCrossingProfiles.Five2282StemCheck24
import Proofs.FourteenCrossingProfiles.Five2282StemCheck25
import Proofs.FourteenCrossingProfiles.Five2282StemCheck27
import Proofs.FourteenCrossingProfiles.Five2282StemCheck28
import Proofs.FourteenCrossingProfiles.Five2282StemCheck29
import Proofs.FourteenCrossingProfiles.Five2282StemCheck30
import Proofs.FourteenCrossingProfiles.Five2282StemCheck32
import Proofs.FourteenCrossingProfiles.Five2282StemCheck33
import Proofs.FourteenCrossingProfiles.Five2282StemCheck34
import Proofs.FourteenCrossingProfiles.Five2282OrderCheck0
import Proofs.FourteenCrossingProfiles.Five2282OrderCheck6
import Proofs.FourteenCrossingProfiles.Five2282OrderCheck12
import Proofs.FourteenCrossingProfiles.Five2282OrderCheck18
import Proofs.FourteenCrossingProfiles.Five2282OrderCheck24
import Proofs.FourteenCrossingProfiles.Five2282OrderCheck30
import Proofs.FourteenCrossingProfiles.Five2282OrderCheck33
import Proofs.FourteenCrossingProfiles.Five2282OrderCheck36

/-! Detection for the five-strand 2, 2, 8, 2 profile. -/

namespace Jones.FourteenCrossing.Five2282

open ThirteenCrossing

private def stemSizes : List Nat := [5, 5, 2, 3, 2, 3, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [2,2,8,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [2,2,8,2] 3 :=
  fiveStemBatches_partition [2,2,8,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [2,2,8,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [2,2,8,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [2,2,8,2]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 3,
      (orders.drop 3).take 0,
      (orders.drop 3).take 5,
      (orders.drop 8).take 0,
      (orders.drop 8).take 0,
      (orders.drop 8).take 0,
      (orders.drop 8).take 6,
      (orders.drop 14).take 0,
      (orders.drop 14).take 0,
      (orders.drop 14).take 6,
      (orders.drop 20).take 0,
      (orders.drop 20).take 6,
      (orders.drop 26).take 0,
      (orders.drop 26).take 7,
      (orders.drop 33).take 9] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck5, stemCheck10, stemCheck12, stemCheck15, stemCheck17, stemCheck20,
      stemCheck22, stemCheck23, stemCheck24, stemCheck25, stemCheck27, stemCheck28, stemCheck29,
      stemCheck30, stemCheck32, stemCheck33, stemCheck34⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [2,2,8,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects6
  · exact rejects12
  · exact rejects18
  · exact rejects24
  · exact rejects30
  · exact rejects33
  · exact rejects36

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [2,2,8,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five2282
