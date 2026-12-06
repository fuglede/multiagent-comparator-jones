import Proofs.FourteenCrossingProfiles.Five3362Signing362
import Proofs.FourteenCrossingProfiles.Five3362Signing363

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects362 : (batchOrders 362).all rejects = true := by
  have batch : batchOrders 362 = [remainingOrders[362]!, remainingOrders[363]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing362, signing363, True.intro⟩

end Jones.FourteenCrossing.Five3362
