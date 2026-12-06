import Proofs.FourteenCrossingProfiles.Five3362Signing216
import Proofs.FourteenCrossingProfiles.Five3362Signing217

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects216 : (batchOrders 216).all rejects = true := by
  have batch : batchOrders 216 = [remainingOrders[216]!, remainingOrders[217]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing216, signing217, True.intro⟩

end Jones.FourteenCrossing.Five3362
