import Proofs.FourteenCrossingProfiles.Five2642Signing46
import Proofs.FourteenCrossingProfiles.Five2642Signing47

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects46 : (batchOrders 46).all rejects = true := by
  have batch : batchOrders 46 = [remainingOrders[46]!, remainingOrders[47]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing46, signing47, True.intro⟩

end Jones.FourteenCrossing.Five2642
