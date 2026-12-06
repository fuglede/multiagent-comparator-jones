import Proofs.FourteenCrossingProfiles.Five2642Signing6
import Proofs.FourteenCrossingProfiles.Five2642Signing7

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects6 : (batchOrders 6).all rejects = true := by
  have batch : batchOrders 6 = [remainingOrders[6]!, remainingOrders[7]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing6, signing7, True.intro⟩

end Jones.FourteenCrossing.Five2642
