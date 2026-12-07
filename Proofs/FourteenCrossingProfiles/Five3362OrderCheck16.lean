import Proofs.FourteenCrossingProfiles.Five3362Signing16
import Proofs.FourteenCrossingProfiles.Five3362Signing17

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects16 : (batchOrders 16).all rejects = true := by
  have batch : batchOrders 16 = [remainingOrders[16]!, remainingOrders[17]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing16, signing17, True.intro⟩

end Jones.FourteenCrossing.Five3362
