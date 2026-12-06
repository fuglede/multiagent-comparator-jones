import Proofs.FourteenCrossingProfiles.Five2642Signing14
import Proofs.FourteenCrossingProfiles.Five2642Signing15

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects14 : (batchOrders 14).all rejects = true := by
  have batch : batchOrders 14 = [remainingOrders[14]!, remainingOrders[15]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing14, signing15, True.intro⟩

end Jones.FourteenCrossing.Five2642
