import Proofs.FourteenCrossingProfiles.Five2642Signing26
import Proofs.FourteenCrossingProfiles.Five2642Signing27

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects26 : (batchOrders 26).all rejects = true := by
  have batch : batchOrders 26 = [remainingOrders[26]!, remainingOrders[27]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing26, signing27, True.intro⟩

end Jones.FourteenCrossing.Five2642
