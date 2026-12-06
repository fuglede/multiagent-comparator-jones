import Proofs.FourteenCrossingProfiles.Five2642Signing152
import Proofs.FourteenCrossingProfiles.Five2642Signing153

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects152 : (batchOrders 152).all rejects = true := by
  have batch : batchOrders 152 = [remainingOrders[152]!, remainingOrders[153]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing152, signing153, True.intro⟩

end Jones.FourteenCrossing.Five2642
