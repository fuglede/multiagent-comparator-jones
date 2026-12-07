import Proofs.FourteenCrossingProfiles.Five3362Signing264
import Proofs.FourteenCrossingProfiles.Five3362Signing265

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects264 : (batchOrders 264).all rejects = true := by
  have batch : batchOrders 264 = [remainingOrders[264]!, remainingOrders[265]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing264, signing265, True.intro⟩

end Jones.FourteenCrossing.Five3362
