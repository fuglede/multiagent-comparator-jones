import Proofs.FourteenCrossingProfiles.Five2642Signing150
import Proofs.FourteenCrossingProfiles.Five2642Signing151

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects150 : (batchOrders 150).all rejects = true := by
  have batch : batchOrders 150 = [remainingOrders[150]!, remainingOrders[151]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing150, signing151, True.intro⟩

end Jones.FourteenCrossing.Five2642
