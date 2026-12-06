import Proofs.FourteenCrossingProfiles.Five4325OrderCheck0

/-! Detection for the five-strand 4, 3, 2, 5 profile. -/

namespace Jones.FourteenCrossing.Five4325

open ThirteenCrossing

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact rejects0

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [4,3,2,5]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five4325
