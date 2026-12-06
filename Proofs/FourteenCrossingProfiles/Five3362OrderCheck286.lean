import Proofs.FourteenCrossingProfiles.Five3362Signing286
import Proofs.FourteenCrossingProfiles.Five3362Signing287

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects286 : (batchOrders 286).all rejects = true := by
  have batch : batchOrders 286 = [remainingOrders[286]!, remainingOrders[287]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing286, signing287, True.intro⟩

end Jones.FourteenCrossing.Five3362
