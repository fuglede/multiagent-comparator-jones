import Proofs.FourteenCrossingProfiles.Five3362Signing54
import Proofs.FourteenCrossingProfiles.Five3362Signing55

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects54 : (batchOrders 54).all rejects = true := by
  have batch : batchOrders 54 = [remainingOrders[54]!, remainingOrders[55]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing54, signing55, True.intro⟩

end Jones.FourteenCrossing.Five3362
