import Proofs.FourteenCrossingProfiles.Five3362Signing318
import Proofs.FourteenCrossingProfiles.Five3362Signing319

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects318 : (batchOrders 318).all rejects = true := by
  have batch : batchOrders 318 = [remainingOrders[318]!, remainingOrders[319]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing318, signing319, True.intro⟩

end Jones.FourteenCrossing.Five3362
