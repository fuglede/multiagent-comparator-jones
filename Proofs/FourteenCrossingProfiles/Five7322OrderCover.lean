import Proofs.FourteenCrossingProfiles.Five7322OrderCheck0
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck5
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck7
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck10
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck15
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck20
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck25
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck30
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck35
import Proofs.FourteenCrossingProfiles.Five7322OrderCheck40

/-! Detection for the five-strand 7, 3, 2, 2 profile. -/

namespace Jones.FourteenCrossing.Five7322

open ThirteenCrossing

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects5
  · exact rejects7
  · exact rejects10
  · exact rejects15
  · exact rejects20
  · exact rejects25
  · exact rejects30
  · exact rejects35
  · exact rejects40

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [7,3,2,2]) hints := by
  intro r listed w eligible knot unit
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  exact detects_of_fivePackedOrder checkedPaths rejected eligible knot unit

end Jones.FourteenCrossing.Five7322
