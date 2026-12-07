import Proofs.FourteenCrossingProfiles.Five3362Signing220
import Proofs.FourteenCrossingProfiles.Five3362Signing221

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects220 : (batchOrders 220).all rejects = true := by
  have batch : batchOrders 220 = [remainingOrders[220]!, remainingOrders[221]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing220, signing221, True.intro⟩

end Jones.FourteenCrossing.Five3362
