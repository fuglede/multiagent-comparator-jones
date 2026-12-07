import Proofs.FourteenCrossingProfiles.Five5225OrderCheck0
import Proofs.FourteenCrossingProfiles.Five5225OrderCheck12

/-! Detection for the five-strand 5, 2, 2, 5 profile. -/

namespace Jones.FourteenCrossing.Five5225

open ThirteenCrossing

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · exact rejects0
  · exact rejects12

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [5,2,2,5]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five5225
