import Proofs.FourteenCrossingProfiles.Five2642Signing24
import Proofs.FourteenCrossingProfiles.Five2642Signing25

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects24 : (batchOrders 24).all rejects = true := by
  have batch : batchOrders 24 = [remainingOrders[24]!, remainingOrders[25]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing24, signing25, True.intro⟩

end Jones.FourteenCrossing.Five2642
