import Proofs.FourteenCrossingProfiles.Five2642Signing44
import Proofs.FourteenCrossingProfiles.Five2642Signing45

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects44 : (batchOrders 44).all rejects = true := by
  have batch : batchOrders 44 = [remainingOrders[44]!, remainingOrders[45]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing44, signing45, True.intro⟩

end Jones.FourteenCrossing.Five2642
