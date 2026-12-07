import Proofs.FourteenCrossingProfiles.Five3362Signing338
import Proofs.FourteenCrossingProfiles.Five3362Signing339

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects338 : (batchOrders 338).all rejects = true := by
  have batch : batchOrders 338 = [remainingOrders[338]!, remainingOrders[339]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing338, signing339, True.intro⟩

end Jones.FourteenCrossing.Five3362
