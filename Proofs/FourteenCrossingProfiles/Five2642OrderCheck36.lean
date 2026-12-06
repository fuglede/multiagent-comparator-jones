import Proofs.FourteenCrossingProfiles.Five2642Signing36
import Proofs.FourteenCrossingProfiles.Five2642Signing37

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects36 : (batchOrders 36).all rejects = true := by
  have batch : batchOrders 36 = [remainingOrders[36]!, remainingOrders[37]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing36, signing37, True.intro⟩

end Jones.FourteenCrossing.Five2642
