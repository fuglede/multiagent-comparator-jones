import Proofs.FourteenCrossingProfiles.Five3362Signing98
import Proofs.FourteenCrossingProfiles.Five3362Signing99

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects98 : (batchOrders 98).all rejects = true := by
  have batch : batchOrders 98 = [remainingOrders[98]!, remainingOrders[99]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing98, signing99, True.intro⟩

end Jones.FourteenCrossing.Five3362
