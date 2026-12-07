import Proofs.FourteenCrossingProfiles.Five2642Signing128
import Proofs.FourteenCrossingProfiles.Five2642Signing129

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects128 : (batchOrders 128).all rejects = true := by
  have batch : batchOrders 128 = [remainingOrders[128]!, remainingOrders[129]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing128, signing129, True.intro⟩

end Jones.FourteenCrossing.Five2642
