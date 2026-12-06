import Proofs.FourteenCrossingProfiles.Five3362Signing182
import Proofs.FourteenCrossingProfiles.Five3362Signing183

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects182 : (batchOrders 182).all rejects = true := by
  have batch : batchOrders 182 = [remainingOrders[182]!, remainingOrders[183]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing182, signing183, True.intro⟩

end Jones.FourteenCrossing.Five3362
