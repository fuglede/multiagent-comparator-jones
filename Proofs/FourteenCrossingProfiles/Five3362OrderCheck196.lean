import Proofs.FourteenCrossingProfiles.Five3362Signing196
import Proofs.FourteenCrossingProfiles.Five3362Signing197

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects196 : (batchOrders 196).all rejects = true := by
  have batch : batchOrders 196 = [remainingOrders[196]!, remainingOrders[197]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing196, signing197, True.intro⟩

end Jones.FourteenCrossing.Five3362
