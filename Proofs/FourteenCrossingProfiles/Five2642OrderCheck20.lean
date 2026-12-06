import Proofs.FourteenCrossingProfiles.Five2642Signing20
import Proofs.FourteenCrossingProfiles.Five2642Signing21

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects20 : (batchOrders 20).all rejects = true := by
  have batch : batchOrders 20 = [remainingOrders[20]!, remainingOrders[21]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing20, signing21, True.intro⟩

end Jones.FourteenCrossing.Five2642
