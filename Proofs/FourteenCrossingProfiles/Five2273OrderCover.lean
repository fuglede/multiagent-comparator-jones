import Proofs.FourteenCrossingProfiles.Five2273StemCheck0
import Proofs.FourteenCrossingProfiles.Five2273StemCheck4
import Proofs.FourteenCrossingProfiles.Five2273StemCheck8
import Proofs.FourteenCrossingProfiles.Five2273StemCheck10
import Proofs.FourteenCrossingProfiles.Five2273StemCheck12
import Proofs.FourteenCrossingProfiles.Five2273StemCheck14
import Proofs.FourteenCrossingProfiles.Five2273StemCheck16
import Proofs.FourteenCrossingProfiles.Five2273StemCheck18
import Proofs.FourteenCrossingProfiles.Five2273StemCheck20
import Proofs.FourteenCrossingProfiles.Five2273StemCheck22
import Proofs.FourteenCrossingProfiles.Five2273StemCheck24
import Proofs.FourteenCrossingProfiles.Five2273StemCheck26
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck0
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck3
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck6
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck9
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck10
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck11
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck12
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck15
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck16
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck17
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck18
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck19
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck21
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck24
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck27
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck28
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck30
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck33
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck34
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck35
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck36
import Proofs.FourteenCrossingProfiles.Five2273OrderCheck39

/-! Detection for the five-strand 2, 2, 7, 3 profile. -/

namespace Jones.FourteenCrossing.Five2273

open ThirteenCrossing

private def stemSizes : List Nat := [4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [2,2,7,3] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [2,2,7,3] 3 :=
  fiveStemBatches_partition [2,2,7,3] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [2,2,7,3] = orders := by
  rw [ordersFor_eq_five_stem_batches [2,2,7,3] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [2,2,7,3]) = [
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 0,
      (orders.drop 0).take 5,
      (orders.drop 5).take 0,
      (orders.drop 5).take 0,
      (orders.drop 5).take 6,
      (orders.drop 11).take 0,
      (orders.drop 11).take 6,
      (orders.drop 17).take 8,
      (orders.drop 25).take 8,
      (orders.drop 33).take 9] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck4, stemCheck8, stemCheck10, stemCheck12, stemCheck14, stemCheck16,
      stemCheck18, stemCheck20, stemCheck22, stemCheck24, stemCheck26⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [2,2,7,3]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects3
  · exact rejects6
  · exact rejects9
  · exact rejects10
  · exact rejects11
  · exact rejects12
  · exact rejects15
  · exact rejects16
  · exact rejects17
  · exact rejects18
  · exact rejects19
  · exact rejects21
  · exact rejects24
  · exact rejects27
  · exact rejects28
  · exact rejects30
  · exact rejects33
  · exact rejects34
  · exact rejects35
  · exact rejects36
  · exact rejects39

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [2,2,7,3]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five2273
