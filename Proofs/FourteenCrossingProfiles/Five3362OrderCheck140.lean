import Proofs.FourteenCrossingProfiles.Five3362Signing140
import Proofs.FourteenCrossingProfiles.Five3362Signing141

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects140 : (batchOrders 140).all rejects = true := by
  have batch : batchOrders 140 = [remainingOrders[140]!, remainingOrders[141]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing140, signing141, True.intro⟩

end Jones.FourteenCrossing.Five3362
