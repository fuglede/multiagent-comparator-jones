import Proofs.FourteenCrossingProfiles.Five2642Signing184
import Proofs.FourteenCrossingProfiles.Five2642Signing185

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects184 : (batchOrders 184).all rejects = true := by
  have batch : batchOrders 184 = [remainingOrders[184]!, remainingOrders[185]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing184, signing185, True.intro⟩

end Jones.FourteenCrossing.Five2642
