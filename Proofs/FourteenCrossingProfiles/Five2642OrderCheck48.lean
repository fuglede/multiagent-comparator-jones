import Proofs.FourteenCrossingProfiles.Five2642Signing48
import Proofs.FourteenCrossingProfiles.Five2642Signing49

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects48 : (batchOrders 48).all rejects = true := by
  have batch : batchOrders 48 = [remainingOrders[48]!, remainingOrders[49]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing48, signing49, True.intro⟩

end Jones.FourteenCrossing.Five2642
