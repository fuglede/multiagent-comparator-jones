import Proofs.FourteenCrossingProfiles.Five2642Signing72
import Proofs.FourteenCrossingProfiles.Five2642Signing73

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects72 : (batchOrders 72).all rejects = true := by
  have batch : batchOrders 72 = [remainingOrders[72]!, remainingOrders[73]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing72, signing73, True.intro⟩

end Jones.FourteenCrossing.Five2642
