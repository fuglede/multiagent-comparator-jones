import Proofs.FourteenCrossingProfiles.Five6242OrderCheck0
import Proofs.FourteenCrossingProfiles.Five6242OrderCheck6
import Proofs.FourteenCrossingProfiles.Five6242OrderCheck12
import Proofs.FourteenCrossingProfiles.Five6242OrderCheck18
import Proofs.FourteenCrossingProfiles.Five6242OrderCheck24
import Proofs.FourteenCrossingProfiles.Five6242OrderCheck30

/-! Detection for the five-strand 6, 2, 4, 2 profile. -/

namespace Jones.FourteenCrossing.Five6242

open ThirteenCrossing

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects6
  · exact rejects12
  · exact rejects18
  · exact rejects24
  · exact rejects30

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [6,2,4,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five6242
