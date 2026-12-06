import Proofs.FourteenCrossingProfiles.Five2642Signing92
import Proofs.FourteenCrossingProfiles.Five2642Signing93

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects92 : (batchOrders 92).all rejects = true := by
  have batch : batchOrders 92 = [remainingOrders[92]!, remainingOrders[93]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing92, signing93, True.intro⟩

end Jones.FourteenCrossing.Five2642
