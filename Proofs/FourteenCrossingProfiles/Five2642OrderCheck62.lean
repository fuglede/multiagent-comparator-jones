import Proofs.FourteenCrossingProfiles.Five2642Signing62
import Proofs.FourteenCrossingProfiles.Five2642Signing63

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects62 : (batchOrders 62).all rejects = true := by
  have batch : batchOrders 62 = [remainingOrders[62]!, remainingOrders[63]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing62, signing63, True.intro⟩

end Jones.FourteenCrossing.Five2642
