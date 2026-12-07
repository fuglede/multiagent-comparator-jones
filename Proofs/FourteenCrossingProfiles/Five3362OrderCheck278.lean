import Proofs.FourteenCrossingProfiles.Five3362Signing278
import Proofs.FourteenCrossingProfiles.Five3362Signing279

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects278 : (batchOrders 278).all rejects = true := by
  have batch : batchOrders 278 = [remainingOrders[278]!, remainingOrders[279]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing278, signing279, True.intro⟩

end Jones.FourteenCrossing.Five3362
