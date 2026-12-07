import Proofs.FourteenCrossingProfiles.Five5252StemCheck0
import Proofs.FourteenCrossingProfiles.Five5252StemCheck5
import Proofs.FourteenCrossingProfiles.Five5252StemCheck10
import Proofs.FourteenCrossingProfiles.Five5252StemCheck15
import Proofs.FourteenCrossingProfiles.Five5252StemCheck20
import Proofs.FourteenCrossingProfiles.Five5252StemCheck25
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck0
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck5
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck10
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck11
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck12
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck15
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck20
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck22
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck23
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck24
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck25
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck30
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck35
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck37
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck40
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck42
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck43
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck44
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck45
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck50
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck55
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck57
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck60
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck62
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck65
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck67
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck70
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck72
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck75
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck80
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck82
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck85
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck87
import Proofs.FourteenCrossingProfiles.Five5252OrderCheck90

/-! Detection for the five-strand 5, 2, 5, 2 profile. -/

namespace Jones.FourteenCrossing.Five5252

open ThirteenCrossing

private def stemSizes : List Nat := [5,5,5,5,5,5]

private def stemBatches : List (List (List Nat)) :=
  (consecutiveSlices 0 stemSizes).map fun (offset,size) => fiveStemBatch [5,2,5,2] offset size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem stemPartition : stemBatches.flatten = maximalRunSeeds [5,2,5,2] 3 :=
  fiveStemBatches_partition [5,2,5,2] stemSizes (by decide +kernel)

private theorem orders_eq : ordersFor 4 [5,2,5,2] = orders := by
  rw [ordersFor_eq_five_stem_batches [5,2,5,2] stemBatches stemPartition]
  have verified : stemBatches.map (ordersFromReflectedLastSeeds 4 [5,2,5,2]) = [
      (orders.drop 0).take 2,
      (orders.drop 2).take 20,
      (orders.drop 22).take 24,
      (orders.drop 46).take 3,
      (orders.drop 49).take 24,
      (orders.drop 73).take 19] := by
    simp only [stemBatches,stemSizes,consecutiveSlices,List.map_cons,List.map_nil,
      List.cons.injEq,and_true,Nat.reduceAdd]
    exact ⟨stemCheck0, stemCheck5, stemCheck10, stemCheck15, stemCheck20, stemCheck25⟩
  rw [List.flatMap_def,verified]
  decide +kernel

private theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [5,2,5,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · exact rejects0
  · exact rejects5
  · exact rejects10
  · exact rejects11
  · exact rejects12
  · exact rejects15
  · exact rejects20
  · exact rejects22
  · exact rejects23
  · exact rejects24
  · exact rejects25
  · exact rejects30
  · exact rejects35
  · exact rejects37
  · exact rejects40
  · exact rejects42
  · exact rejects43
  · exact rejects44
  · exact rejects45
  · exact rejects50
  · exact rejects55
  · exact rejects57
  · exact rejects60
  · exact rejects62
  · exact rejects65
  · exact rejects67
  · exact rejects70
  · exact rejects72
  · exact rejects75
  · exact rejects80
  · exact rejects82
  · exact rejects85
  · exact rejects87
  · exact rejects90

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [5,2,5,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five5252
