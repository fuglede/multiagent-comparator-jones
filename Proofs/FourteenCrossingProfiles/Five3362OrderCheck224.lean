import Proofs.FourteenCrossingProfiles.Five3362Signing224
import Proofs.FourteenCrossingProfiles.Five3362Signing225

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects224 : (batchOrders 224).all rejects = true := by
  have batch : batchOrders 224 = [remainingOrders[224]!, remainingOrders[225]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing224, signing225, True.intro⟩

end Jones.FourteenCrossing.Five3362
