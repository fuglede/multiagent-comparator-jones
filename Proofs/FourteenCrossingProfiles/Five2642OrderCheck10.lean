import Proofs.FourteenCrossingProfiles.Five2642Signing10
import Proofs.FourteenCrossingProfiles.Five2642Signing11

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects10 : (batchOrders 10).all rejects = true := by
  have batch : batchOrders 10 = [remainingOrders[10]!, remainingOrders[11]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing10, signing11, True.intro⟩

end Jones.FourteenCrossing.Five2642
