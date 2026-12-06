import Proofs.FourteenCrossingProfiles.Five2642Signing196
import Proofs.FourteenCrossingProfiles.Five2642Signing197

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects196 : (batchOrders 196).all rejects = true := by
  have batch : batchOrders 196 = [remainingOrders[196]!, remainingOrders[197]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing196, signing197, True.intro⟩

end Jones.FourteenCrossing.Five2642
