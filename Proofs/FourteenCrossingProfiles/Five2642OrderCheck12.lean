import Proofs.FourteenCrossingProfiles.Five2642Signing12
import Proofs.FourteenCrossingProfiles.Five2642Signing13

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects12 : (batchOrders 12).all rejects = true := by
  have batch : batchOrders 12 = [remainingOrders[12]!, remainingOrders[13]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing12, signing13, True.intro⟩

end Jones.FourteenCrossing.Five2642
