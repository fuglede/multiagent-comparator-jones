import Proofs.FourteenCrossingProfiles.Five3362Signing96
import Proofs.FourteenCrossingProfiles.Five3362Signing97

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects96 : (batchOrders 96).all rejects = true := by
  have batch : batchOrders 96 = [remainingOrders[96]!, remainingOrders[97]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing96, signing97, True.intro⟩

end Jones.FourteenCrossing.Five3362
