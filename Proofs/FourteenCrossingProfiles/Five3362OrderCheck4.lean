import Proofs.FourteenCrossingProfiles.Five3362Signing4
import Proofs.FourteenCrossingProfiles.Five3362Signing5

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects4 : (batchOrders 4).all rejects = true := by
  have batch : batchOrders 4 = [remainingOrders[4]!, remainingOrders[5]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing4, signing5, True.intro⟩

end Jones.FourteenCrossing.Five3362
