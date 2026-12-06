import Proofs.FourteenCrossingProfiles.Five3362Signing262
import Proofs.FourteenCrossingProfiles.Five3362Signing263

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects262 : (batchOrders 262).all rejects = true := by
  have batch : batchOrders 262 = [remainingOrders[262]!, remainingOrders[263]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing262, signing263, True.intro⟩

end Jones.FourteenCrossing.Five3362
