import Proofs.FourteenCrossingProfiles.Five3632UnsignedOrders
import Proofs.FourteenCrossingProfiles.Five3632RetainedOrders
import Proofs.FourteenCrossingProfiles.Five3632SigningBatches

/-! Detection for the five-strand 3, 6, 3, 2 profile. -/

namespace Jones.FourteenCrossing.Five3632

open ThirteenCrossing

private theorem mem_batch {r : List Nat}
    (listed : r ∈ (ordersFor 4 [3,6,3,2]).filter (fun q => !(cyclicExclusions 4).contains q)) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [orders_eq, remainingOrders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

theorem covered : PackedOrdersCovered 4
    ((ordersFor 4 [3,6,3,2]).filter (fun r => !(cyclicExclusions 4).contains r)) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact FiveBandCases.detects_of_checkOrder checkedPaths checkedCodes rejected eligible knot unit

end Jones.FourteenCrossing.Five3632
