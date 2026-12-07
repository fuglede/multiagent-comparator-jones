import Proofs.FourteenCrossingProfiles.Five3362Signing312
import Proofs.FourteenCrossingProfiles.Five3362Signing313

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects312 : (batchOrders 312).all rejects = true := by
  have batch : batchOrders 312 = [remainingOrders[312]!, remainingOrders[313]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing312, signing313, True.intro⟩

end Jones.FourteenCrossing.Five3362
