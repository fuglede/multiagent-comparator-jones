import Proofs.FourteenCrossingProfiles.Five2642Signing28
import Proofs.FourteenCrossingProfiles.Five2642Signing29

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects28 : (batchOrders 28).all rejects = true := by
  have batch : batchOrders 28 = [remainingOrders[28]!, remainingOrders[29]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing28, signing29, True.intro⟩

end Jones.FourteenCrossing.Five2642
