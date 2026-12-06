import Proofs.FourteenCrossingProfiles.Five3362Signing200
import Proofs.FourteenCrossingProfiles.Five3362Signing201

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects200 : (batchOrders 200).all rejects = true := by
  have batch : batchOrders 200 = [remainingOrders[200]!, remainingOrders[201]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing200, signing201, True.intro⟩

end Jones.FourteenCrossing.Five3362
